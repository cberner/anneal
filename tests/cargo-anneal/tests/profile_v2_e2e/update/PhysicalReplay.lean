-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalCollect
import PhysicalRun
import BlocksReplay

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

variable {fixed : Bool} {c : Config} {k : Bytes} {q : Schedule} {d : Subcall}

private theorem inner {i j k : Nat} {xs : List (Nat × Nat)}
    (h : Joined i k ((j, k) :: xs)) : Joined i j xs := by
  cases h with
  | cons earlier => exact earlier

-- The frame witnesses come from the primitive supply. Neither
-- the combined subtree log nor its partition is an input.
theorem replay (calls : Explains fixed c k q d) :
    Physical.Law fixed c k q d := by
  intro σ τ e a db h pos z y path dst id args out event recurse span valid seen
  obtain ⟨_, ⟨ys, ran⟩, _⟩ := calls id args out event recurse
  obtain ⟨bills, issued, total, _⟩ := Charges.checked.1 ys _ ran
  obtain ⟨ids, delivered, zero, moves, times, stops, inputs⟩ := seen
  have connected := joined (fixed := fixed) (e := e) (a := a.abi)
    (pos := pos) path 0 (pos y)
  rw [stops] at connected
  have pathOk := inner connected
  obtain ⟨slots, head, paid, parts⟩ := collect (Blocks.compile issued) inputs pathOk
  rw [total] at paid parts
  have last := paid.size
  rw [Nat.zero_add] at last
  refine ⟨last, paid, (transitions span moves (Nat.le_refl _) valid paid
        (tail := q.root) rfl).2,
    ys, bills, recorded ids slots, delivered.trans head, ?_, issued⟩
  have groups := partition (fixed := fixed) (q := q) (h := h)
    span moves (Nat.le_refl _)
  rw [start, zero] at groups
  rw [groups, ← List.map_reverse, stops, List.map_cons, parts q q.root rfl]
  simp only [batch, Nat.sub_self, List.take_zero]

end Update.Descent.Physical
