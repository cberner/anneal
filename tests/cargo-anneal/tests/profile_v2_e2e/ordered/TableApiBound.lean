-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiBoundSpec
import TableApiOpen

namespace TableApi
open Spec Dispatch Point

private theorem emptyBound (hi f h a) : EmptyBound hi f h a := by
  cases hi <;> cases f <;> cases a <;> exact ⟨fun _ => rfl, rfl, fun _ => rfl⟩

private theorem liveBound (hi f h sum a r n) : LiveBound hi f h sum a r n := by
  cases hi <;> cases f <;> cases a <;>
    exact ⟨⟨fun _ => rfl, rfl, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, rfl⟩⟩

private theorem legalGap {c k} (hi : Bool) (ok : Scan.Legal c k) :
    Scan.LegalGap c (target hi k) := by
  cases hi <;> cases k <;> exact ok

theorem boundLaw : BoundLaw := by
  intro f c cmp types order s allow d t valid small h sum hi a legal g w
  obtain ⟨root, tree, live⟩ := source types order valid small h sum
  cases t with
  | none =>
    exact ⟨live.2.2, emptyBound _ _ _ _, fun _ impossible => False.elim (List.not_mem_nil impossible),
      fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | some t =>
    rw [Update.singleton] at small
    obtain ⟨page, stored, _, _, init⟩ := live
    have scan := (Scan.family f order (types.1.trans types.2.symm)).2.2.1 s allow
    exact ⟨page, stored, init, liveBound _ _ _ _ _ _ _, Scan.new_cursor _,
      scan.seek d t (Nat.le_of_lt (Point.height valid small)) valid g
        (legalGap hi legal) [] none false []⟩

end TableApi
