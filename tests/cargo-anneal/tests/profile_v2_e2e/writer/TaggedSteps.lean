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

namespace EmptyEdit
open Trusted.MirSemantics Trusted.Framework Update.Machine

-- Preserve every continuation of this prefix, including the list of
-- services it still needs and the number of steps it can take.
def Through (e : Engine StateTb) (f : Stub StateTb) (q : Query)
    (steps : Nat) (paid : List Nat) (s : StateTb) :=
  ∀ k rest, (e.boot q).toOption.bind (execute e f (k + steps) (paid ++ rest)) =
    execute e f k rest s

variable {e : Engine StateTb} {f : Stub StateTb} {q : Query}
  {n : Nat} {ids : List Nat} {x y : StateTb}

theorem began (hit : (e.boot q).toOption.bind (first e f n ids) = some x) :
    Through e f q n ids x := by
  intro k rest
  cases boot : (e.boot q).toOption with
  | none => rw [boot] at hit; cases hit
  | some s =>
    rw [boot] at hit
    exact after e f (x := s) (ids := ids) (n := n) hit k rest

theorem Through.next (p : Through e f q n ids x) (m : Nat) (more : List Nat)
    (hit : first e f m more x = some y) :
    Through e f q (m + n) (ids ++ more) y := by
  intro k rest
  rw [← Nat.add_assoc, List.append_assoc, p]
  exact after e f hit k rest

-- Recover the original invocation. The last proof must reduce to
-- the full return, including all allocations in the caller.
theorem Through.complete {calls : List Nat} {out : Out}
    (p : Through e f q n ids x) (m : Nat) (more : List Nat)
    (budget : m + n = 3600) (paid : ids ++ more = calls)
    (last : execute e f m more x = some out) :
    record e f q calls = some out := by
  have ok := (p m more).trans last
  rw [budget, paid] at ok
  unfold record
  cases start : e.boot q with
  | ok _ => rw [start] at ok; exact ok
  | error _ => rw [start] at ok; cases ok

end EmptyEdit

namespace FirstInsert.Tagged
open Trusted.MirSemantics Trusted.Framework Update Update.Machine

variable (fixed : Bool)

noncomputable def machine := borrows (insertId fixed)
noncomputable def start : Option StateTb := ((machine fixed).boot (input fixed)).toOption

abbrev Through := EmptyEdit.Through (machine fixed) (resume fixed) (input fixed)

noncomputable def cut (n : Nat) (ids : List Nat) :=
  EmptyEdit.first (machine fixed) (resume fixed) n ids

theorem began {fixed : Bool} {n : Nat} {ids : List Nat} {x : StateTb}
    (hit : (start fixed).bind (cut fixed n ids) = some x) :
    Through fixed n ids x :=
  EmptyEdit.began hit

end FirstInsert.Tagged
