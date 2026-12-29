-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TracePublic

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Machine

variable {τ : Type}

abbrev EntryPoint := Nat × Nat × Nat

-- Follow the real wrappers up to the call terminator. Demand that
-- the whole prefix has published nothing, then match its full state.
noncomputable def seek (t : EditCheck.Case State) (a : Adapter State τ)
    (site : EntryPoint) : Nat → State → Option State
  | 0, _ => none
  | n+1, x =>
    match x.frames with
    | [] => none
    | f :: _ =>
      if (f.defId, f.blockIdx, f.stmtIdx) == site then some x
      else
        match EditCheck.proceed t.e t.f x with
        | none => none
        | some y =>
          if (publication a (x, y)).isNone then seek t a site n y else none

noncomputable def beginCall (t : EditCheck.Case State) (a : Adapter State τ)
    (site : EntryPoint) (n : Nat) :=
  match t.e.boot t.q with
  | .ok x => seek t a site n x
  | .error _ => none

-- Resume from the returned worker. Keep the remaining publications
-- and reject an error, insufficient fuel or a non-returning exit.
noncomputable def endCall (t : EditCheck.Case State) (a : Adapter State τ) :
    Nat → State → Option (List Posting)
  | 0, _ => none
  | n+1, x =>
    match EditCheck.proceed t.e t.f x with
    | some y => (endCall t a n y).map (addPosting a x y)
    | none =>
      match t.e.tick x with
      | .done (.returned _) => some []
      | _ => none

variable {t : EditCheck.Case State} {a : Adapter State τ} {x y : State}
    {site : EntryPoint} {out : Out} {sites rest : List Posting} {n m : Nat}

private theorem earlier (h : seek t a site n x = some y)
    (done : Through t a y out sites) : Through t a x out sites := by
  induction n generalizing x with
  | zero => cases h
  | succ n ih =>
    rw [seek] at h
    split at h
    · cases h
    split at h
    · cases h
      exact done
    split at h
    · cases h
    · rename_i z advanced
      cases seen : publication a (x, z) with
      | some => rw [seen] at h; cases h
      | none =>
        rw [seen] at h
        have path := Through.step (EditCheck.next advanced) (ih h)
        rw [addPosting, seen] at path
        exact path

private theorem later (h : endCall t a n x = some rest) :
    ∃ out, Through t a x out rest := by
  induction n generalizing x rest with
  | zero => cases h
  | succ n ih =>
    rw [endCall] at h
    split at h
    · rename_i z advanced
      obtain ⟨more, run, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, done⟩ := ih run
      exact ⟨_, .step (EditCheck.next advanced) done⟩
    · split at h
      · rename_i v last
        cases h
        exact ⟨_, .done last⟩
      · cases h

-- The outer segments follow the raw machine and its handler.
-- Only the worker uses the list of issued writes for loan checks.
-- Carry the original adapter through all three segments.
theorem throughCall {w : EditCheck.Worker State}
    (first : beginCall w.raw a site n = some x)
    (middle : Issued w a x y sites)
    (last : endCall w.raw a m y = some rest) :
    CompleteCall w.raw a (sites ++ rest) := by
  obtain ⟨path, steps, rfl⟩ := middle
  obtain ⟨out, done⟩ := later last
  have segment := EditCheck.Case.crossed steps
  have trace := Through.prepend (t := w.raw) segment done
  unfold beginCall at first
  split at first
  · rename_i s boot
    exact Through.complete boot (earlier first trace)
  · cases first

end Update.Descent.Client
