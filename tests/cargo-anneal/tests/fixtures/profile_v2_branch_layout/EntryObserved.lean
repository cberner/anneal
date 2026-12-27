-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySuccessSpec
import EntryResponse

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

-- A finite consistency check for progress. Repeated calls at a site
-- in these entry blocks always have the same answer (including the
-- width queries and both pushes). Evaluate the header independently.
private def lookup (id : Nat) : List Event → Option Data
  | .call i _ x :: es => if Nat.beq id i then some x else lookup id es
  | _ => none

private def Agrees (byte : Bool) (table : List Event) : List Event → Prop
  | [] => True
  | .call i args x :: es =>
    (if Nat.beq i Site.newRoot then newHeader byte args = some x
     else lookup i table = some x) ∧ Agrees byte table es
  | _ => False

private theorem consistent {byte table es} (ok : Agrees byte table es) :
    Constructors byte es ∧
    ∀ id args x, Event.call id args x ∈ es →
      if Nat.beq id Site.newRoot then newHeader byte args = some x
      else lookup id table = some x := by
  induction es with
  | nil => exact ⟨trivial, by intro _ _ _ h; cases h⟩
  | cons hd es ih =>
    cases hd with
    | call i args v =>
      obtain ⟨ctor, mem⟩ := ih ok.2
      refine ⟨?_, ?_⟩
      · have head := ok.1
        rw [Constructors]
        cases h : Nat.beq i Site.newRoot with
        | false => exact ctor
        | true =>
          rw [h] at head
          exact ⟨head, ctor⟩
      · intro id xs x h
        cases h with
        | head => exact ok.1
        | tail _ h => exact mem _ _ _ h
    | _ => cases ok

private theorem observe {c b init pub es ds v r} (byte : Bool)
    (body : Returns c b init pub es ds v r)
    (ok : Agrees byte es es) : Observed byte c b init pub es ds v r := by
  obtain ⟨ctors, mem⟩ := consistent ok
  refine ⟨⟨⟨pub, es, ds, v, r⟩, body.1, ?_⟩, ?_⟩
  · change Answers byte es pub es pub
    intro id args value h
    have got := mem _ _ _ h
    refine ⟨fun _ => rfl, ?_⟩
    cases eq : Nat.beq id Site.newRoot with
    | true =>
      rw [eq] at got
      exact got
    | false =>
      intro x hx
      have same := mem _ _ _ hx
      rw [eq] at got same
      exact Option.some.inj (got.symm.trans same)
  · exact fun _ ran answers => Observation.matchesRun ran answers body ctors

theorem observeCreate {b c q k v page} (byte : Bool)
    (body : create b c q k v page) :
    Observed byte c b (initial c (.bytes k) (.bytes v) absent) none
      (spawn c q k v page) [] (success (.fields [absent, guard 0]))
      (present (header q 999 1)) := by
  refine observe byte body ?_
  cases byte <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, trivial⟩

theorem observeRaise {b a r x} (byte : Bool) (body : promote b a r x) :
    Raised byte b a r x := by
  cases r with
  | mk left other guard old =>
    cases other with
    | none =>
      refine observe byte body ?_
      cases byte <;> exact ⟨rfl, rfl, rfl, trivial⟩
    | some pair =>
      obtain ⟨k, y⟩ := pair
      refine observe byte body ?_
      cases byte <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem observeEmpty {b c k allow} (byte : Bool) (body : empty b c k allow) :
    Observed byte c b (Driver.initial c k allow absent) none [] []
      (success absent) absent := observe byte body trivial

theorem observeMiss {b c p page key sum n allow} (byte : Bool)
    (body : miss b c p page key sum n allow) :
    Observed byte c b (Driver.initial c key allow (present (header p sum n))) none
      [Driver.loaded c p page, Driver.descend c p page key allow false (subtree p)]
      [] (success absent) (present (header p sum n)) :=
  observe byte body ⟨rfl, rfl, trivial⟩

theorem observeRemove {b c p page key sum n allow res root} (byte : Bool)
    (body : remove b c p page key sum n allow res root) :
    Observed byte c b (Driver.initial c key allow (present (header p sum n)))
      (some root) [Driver.loaded c p page, Driver.descend c p page key allow true res,
        Driver.finish c res (n - 1)] [] (success (Driver.found true)) root :=
  observe byte body ⟨rfl, rfl, rfl, trivial⟩

end Direct
