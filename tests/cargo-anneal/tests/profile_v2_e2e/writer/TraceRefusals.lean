-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceLeaf
import FrameUnique

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client

-- Check the controller indices in both captured specializations.
example : [183, 191, 181, 180, 190].map (Descent.native true) =
    [137, 143, 180, 197, 179] := rfl

example : [183, 191, 181, 180, 190].map (Descent.native false) =
    [99, 140, 174, 193, 173] := rfl

private theorem only {p : Frame.Code} {x y : Data}
    (left : Frame.Executes p x) (right : Frame.Executes p y) : x = y := by
  obtain ⟨_, l, r⟩ := left
  obtain ⟨_, m, s⟩ := right
  exact Frame.unique r s (l.trans m.symm)

private theorem unique {xs : List Data}
    (ran : Descent.Subcall.Runs true c key xs [] (.miss leaf)) :
    xs = [unchanged, unchanged] := by
  obtain ⟨lower, _⟩ := ran
  obtain ⟨⟨_, second, first⟩, _⟩ := replayed
  cases xs with
  | nil => cases lower
  | cons x xs =>
    cases xs with
    | nil => cases lower
    | cons y rest =>
      obtain ⟨empty, entered, done⟩ := lower
      have eq : rest = [] := empty
      subst rest
      cases only second entered
      cases only first done
      rfl

private def Accepts (r : Row) :=
  ∃ ys, Descent.Slots true (.miss leaf) r ys ∧
    Descent.Subcall.Runs true c key ys [] (.miss leaf)

example : Accepts returns := ⟨_, ⟨rfl, rfl⟩, replayed⟩

-- Equal values in the two return slots do not permit swapping the
-- two frames or suppressing the inner return.
example : ¬ Accepts [(180, some unchanged), (143, some unchanged)] := by
  rintro ⟨_, ⟨ids, _⟩, _⟩
  cases ids

example : ¬ Accepts [(143, some unchanged)] := by
  rintro ⟨_, ⟨ids, _⟩, _⟩
  cases ids

-- Keep the parent unchanged but replace the child's result with
-- an empty tree. An unreadable inner return is also a failure.
example : ¬ Accepts [(143, some unchanged), (180, some (Driver.answer gone false))] := by
  rintro ⟨_, ⟨_, outputs⟩, ran⟩
  rw [unique ran] at outputs
  cases outputs

example : ¬ Accepts [(143, some unchanged), (180, none)] := by
  rintro ⟨_, ⟨_, outputs⟩, ran⟩
  rw [unique ran] at outputs
  cases outputs

-- The caller sees the outer result in its own destination. The
-- two inner slots alone do not establish that transfer.
example : ¬ Sample.Valid true c key (.miss leaf)
    { observed with received := none } := by
  rintro ⟨ys, _, ⟨_, read⟩, dst, _, _⟩
  cases ys with
  | nil => cases read
  | cons => cases dst

-- Neither frame of a miss writes a page. Even an extra empty
-- group would put the return boundary in the wrong place.
example : ¬ Sample.Valid true c key (.miss leaf)
    { observed with windows := [[], [], [], []] } := by
  rintro ⟨ys, _, ⟨_, slots⟩, _, windows, _, rfl⟩
  have eq := congrArg List.length slots
  rw [List.length_map, List.length_map] at eq
  rw [← eq] at windows
  cases windows

example (r : Request) : ¬ Sample.Valid true c key (.miss leaf)
    { observed with windows := [[r], [], []] } := by
  rintro ⟨_, _, _, _, windows, _⟩
  cases windows

-- A publication on the pop belongs to that frame. The next
-- window starts immediately after the edge, even if it was
-- the last step of the descent.
example {σ τ : Type} (fixed : Bool) (e : Engine σ) (a : Adapter σ τ)
    (edge : σ × σ) (r : Request)
    (pop : (Descent.capture fixed e a.abi edge).isSome = true)
    (write : a.published edge = [r]) :
    (Descent.Charges.groups fixed e a [edge]).reverse = [[], [r]] := by
  rw [Descent.Charges.groups, pop, write]
  rfl

end Miss
