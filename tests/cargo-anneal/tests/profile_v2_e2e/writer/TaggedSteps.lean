-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedPage
import CutPrepare

namespace FirstInsert.Tagged
open Trusted.MirSemantics Trusted.Framework Update Update.Machine

variable (fixed : Bool)

noncomputable def machine := borrows (insertId fixed)
noncomputable def start : Option StateTb := ((machine fixed).boot (input fixed)).toOption

-- Preserve every continuation of this prefix, including the list of
-- services it still needs and the number of steps it can take.
def Through (steps : Nat) (paid : List Nat) (s : StateTb) :=
  ∀ k rest, (start fixed).bind
    (EmptyEdit.execute (machine fixed) (resume fixed) (k + steps) (paid ++ rest)) =
    EmptyEdit.execute (machine fixed) (resume fixed) k rest s

noncomputable def cut (n : Nat) (ids : List Nat) :=
  EmptyEdit.first (machine fixed) (resume fixed) n ids

variable {fixed} {n : Nat} {ids : List Nat} {x y : StateTb}

theorem began (hit : (start fixed).bind (cut fixed n ids) = some x) :
    Through fixed n ids x := by
  intro k rest
  cases boot : start fixed with
  | none => rw [boot] at hit; cases hit
  | some s =>
    rw [boot] at hit
    exact EmptyEdit.after _ _ (x := s) (ids := ids) (n := n) hit k rest

theorem Through.next (p : Through fixed n ids x) (m : Nat) (more : List Nat)
    (hit : cut fixed m more x = some y) :
    Through fixed (m + n) (ids ++ more) y := by
  intro k rest
  rw [← Nat.add_assoc, List.append_assoc, p]
  exact EmptyEdit.after _ _ hit k rest

-- Recover the original invocation. The last proof must reduce to
-- the full return, including all allocations in the caller.
theorem Through.complete (p : Through fixed n ids x) (m : Nat) (more : List Nat)
    (budget : m + n = 3600) (paid : ids ++ more = calls)
    (last : EmptyEdit.execute (machine fixed) (resume fixed) m more x =
      some (firstReturn fixed)) :
    EmptyEdit.record (machine fixed) (resume fixed) (input fixed) calls =
      some (firstReturn fixed) := by
  have ok := (p m more).trans last
  rw [budget, paid] at ok
  unfold start at ok
  unfold EmptyEdit.record
  cases first : (machine fixed).boot (input fixed) with
  | ok _ => rw [first] at ok; exact ok
  | error _ => rw [first] at ok; cases ok

end FirstInsert.Tagged
