-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestFrames

namespace MVCC.Candidate
open BitmapOps TakePlan TypedCalls MirEvidenceBuddyMir
open MergePlan (Region)

-- A rejected region must actually fail its first alloc_inner.
-- Neither allocation policy can modify an order bitmap on that path.
structure Miss where
  region : Nat
  layout : Region
  levels : Levels

def Rejected (a : Grid) (d : Nat) (m : Miss) :=
  Input m.layout a m.region m.levels ∧ (take m.layout a m.region d m.levels).index = none

structure Failure where
  caller : Call
  attempt : TakeFrames.Log

def body (low : Bool) := if low then body_findLow else body_alloc
def path (low : Bool) : List Nat := if low then [1] else []

def Failed (a : Grid) (low : Bool) (d : Nat) (m : Miss) (f : Failure) :=
  Uses (body low) (path low) f.caller ∧ f.attempt.levels = m.levels ∧
    TakeFrames.Bound m.layout a m.region d f.attempt

structure Exhaustion (a : Grid) (low : Bool) (d : Nat) (m : Miss) (f : Failure) : Prop where
  parent : MirView.trace (body low) (path low) = some f.caller.events
  nested : TakeFrames.Seen m.layout a m.region d f.attempt
  unchanged : TakeFrames.execute a m.region m.levels f.attempt.steps = some (a, none)
  full : Full a m.region d

-- Both policies use the request's region and order. Only the
-- lowest policy performs a race and a second splitting loop.
inductive InRegion (r : Region) (a : Grid) : Bool → M1.Page → Grid → Prop where
  | normal {z d l i} (ok : Input r a z l) (hit : (take r a z d l).index = some i) :
    InRegion r a false ⟨z, i, d⟩ (take r a z d l).grid
  | lowest {p best b ts c} (run : LowestPlan.Race r a p.region p.order r.top best b ts)
      (cut : Reservation.Split b best c p) : InRegion r a true p c

def Ready (a : Grid) (low : Bool) (p : M1.Page) (b : Grid) :=
  ∃ r, InRegion r a low p b

inductive Log where
  | normal (layout : Region) (caller : Call) (attempt : TakeFrames.Log)
  | lowest (layout : Region) (records : LowestFrames.Log)

def Log.region : Log → Region
  | .normal r _ _ | .lowest r _ => r

inductive Bound (a : Grid) : Bool → M1.Page → Grid → Log → Prop where
  | normal {r z d i t u} (uses : Uses body_alloc [] t) (attempt : TakeFrames.Bound r a z d u)
      (hit : (take r a z d u.levels).index = some i) :
    Bound a false ⟨z, i, d⟩ (take r a z d u.levels).grid (.normal r t u)
  | lowest {r p best b ts c u}
      (run : LowestPlan.Race r a p.region p.order r.top best b ts)
      (cut : Reservation.Split b best c p)
      (caller : LowestFrames.Bound r p.region ts (best.order - p.order) u) :
    Bound a true p c (.lowest r u)

def Result (a : Grid) (low : Bool) (p : M1.Page) (c : Grid) : Log → Prop
  | .normal r t u =>
    low = false ∧ MirView.trace body_alloc [] = some t.events ∧
    TakeFrames.Seen r a p.region p.order u ∧
    TakeFrames.execute a p.region u.levels u.steps = some (c, some p.index) ∧
    RegionLimits.Valid r c p
  | .lowest r u =>
    low = true ∧ ∃ ts b best, LowestFrames.Seen r a ts b best c p u

structure Seen (a : Grid) (low : Bool) (p : M1.Page) (c : Grid) (log : Log) : Prop where
  records : Result a low p c log
  issued : Reservation.Pick a low p c
  minimum : low = true → ∀ x, LowestExtent.Available a p.region p.order x ↔ p.start ≤ x

def Law :=
  (∀ a low d m, Rejected a d m → (∃ f, Failed a low d m f) ∧
    ∀ f, Failed a low d m f → Exhaustion a low d m f) ∧
  ∀ a low p c, (Ready a low p c ↔ ∃ log, Bound a low p c log) ∧
    ∀ log, Bound a low p c log → Seen a low p c log

end MVCC.Candidate
