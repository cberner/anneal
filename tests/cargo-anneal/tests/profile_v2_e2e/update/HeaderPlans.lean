-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderSpan
import EntryResponse
import PublicationsPlans

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Caller
open Spec Dispatch TreeFlow TreeEdit PageLog

-- The schedule uses the M2 site name, whose body is at index 44
-- there. Recover the value specified by that very constructor.
private theorem value {byte es xs v}
    (known : Direct.Constructors byte es)
    (member : Event.call Site.newRoot xs v ∈ es) : v = .fields xs := by
  induction es with
  | nil => cases member
  | cons e rest ih =>
    cases member with
    | head =>
      rw [Direct.Constructors, Nat.beq_refl] at known
      obtain ⟨got, _⟩ := known
      unfold Direct.newHeader at got
      split at got
      · rename_i p sum n
        exact Option.some.inj (got.symm.trans ((Direct.headerLaw byte).2.2.2 p sum n))
      · cases got
    | tail _ tail =>
      apply ih _ tail
      cases e with
      | call id args x =>
        rw [Direct.Constructors] at known
        split at known
        · exact known.2
        · exact known
      | _ => exact known

-- These facts come from the installed programs, the service
-- boundary and the issued plan. No observed replies occur here.
def Ready {σ : Type} (e : Engine σ) (s : Service σ) (fixed : Bool) (q : Schedule) :=
  (∃ id, Plan.Installed id e) ∧ External e s ∧ Direct.Constructors (!fixed) q.events

theorem Ready.received {σ : Type} {e : Engine σ} {s : Service σ}
    {fixed : Bool} {q : Schedule} {a : Layout σ} {xs v z y path dst}
    (h : Ready e s fixed q)
    (member : Event.call Site.newRoot xs v ∈ q.events)
    (args : Incoming e a z xs) (span : Segment e s (e.depth z) z y path)
    (ok : observed e a xs dst y path = true) : a.reg y dst = some v := by
  obtain ⟨⟨_, actual⟩, outside, known⟩ := h
  rw [value known member]
  exact result actual outside args span ok

theorem spawn (fixed : Bool) (c : Config) (p : Page) (buf k v : Bytes) :
    Direct.Constructors (!fixed) (Plan.spawn c p buf k v).q.events := by
  cases fixed <;> exact ⟨rfl, True.intro⟩

theorem insert (fixed : Bool) (n : Nat) (w : Direct.Reads.Path) (g : Rebuild.Grant) :
    Direct.Constructors (!fixed) (Plan.insert n w g).q.events := by
  dsimp only [Plan.insert, Direct.topCalls]
  split
  · cases fixed <;> exact ⟨rfl, True.intro⟩
  · cases fixed <;> exact ⟨rfl, True.intro⟩

end Update.Machine.Header
