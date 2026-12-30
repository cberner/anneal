-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedReceipt
import PhysicalBytes
import PublicationsPrefix

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

variable {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : History τ} {pos : σ → Nat}

private theorem endState {z y : σ} {n : Nat} {path : List (σ × σ)}
    (span : Segment e a.service n z y path) (seen : Versions a h pos path) :
    a.state y = h.state (pos y) := by
  induction span with
  | stop => exact (seen _ (.head _)).2
  | more _ _ _ ih => exact ih (fun p inside => seen p (.tail _ inside))

-- Derive both the unpaid suffix and the correspondence of the
-- consumed prefix with the versioned store from the issued events.
def Paid (q : Schedule) (db : Direct.Backend τ) (c : Config) (h : History τ)
    (n : Nat) (es : List Event) :=
  ∃ rs, q.requests = rs ++ es.flatMap (writes q) ∧ Matches db c h 0 n rs

theorem prior (bodies : Header.Ready e a.service fixed q)
    (all : Publications.Complete q) (law : Physical.Law fixed c k q d)
    (pub : a.published = charges q pos) (valid : h.Valid db)
    (localABI : Worker fixed k d e a db h pos c id b init q input)
    (arrived : Arrived e a c id b init q input pc s es ds x) :
    Paid q db c h (pos x) es ∧ a.state x = h.state (pos x) := by
  induction arrived with
  | first start =>
    obtain ⟨zero, same⟩ := localABI.start _ start
    rw [zero]
    exact ⟨⟨[], all, Nat.le_refl _, Nat.zero_le _, rfl⟩, same⟩
  | step reached step take lead span ih =>
    obtain ⟨⟨rs, split, paid⟩, _⟩ := ih
    have more := localABI.advance _ _ _ _ _ _ _ _ _ _ _ _
      reached step take lead
    obtain ⟨seen, start, _, states, _⟩ := more _ _ span
    obtain ⟨_, _, bytes⟩ := charge bodies law pub valid reached take span seen
    rw [Publications.stepWrites step take, ← List.append_assoc] at split
    rw [start] at bytes
    exact ⟨⟨_, split, paid.join bytes⟩, endState span states⟩

end Update.Descent.Versioned
