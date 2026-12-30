-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapSearch
import RegionLimits

namespace MVCC.TakePlan
open BitmapOps
open MergePlan (Region)
open Buddy (whole left right)

-- Each order has its own bitmap levels. The successful or failed
-- probe comes from those bits before any split changes a lower level.
abbrev Levels := Nat → List Plane

structure Input (r : Region) (a : Grid) (z : Nat) (levels : Levels) : Prop where
  top : r.top ≤ 20
  blocks : RegionLimits.Contains r z a
  complete : ∀ d, d ≤ r.top → BitmapSearch.Packed (a z d) (levels d)

inductive Route where
  | limit
  | hit (i : Nat)
  | miss
  | split (parent : Nat)

structure Visit where
  order : Nat
  route : Route

structure Result where
  index : Option Nat
  grid : Grid
  path : List Visit

def limit (a : Grid) (d : Nat) : Result := ⟨none, a, [⟨d, .limit⟩]⟩

def hit (a : Grid) (z d i : Nat) : Result :=
  ⟨some i, BitmapOps.put a ⟨z, i, d⟩ true, [⟨d, .hit i⟩]⟩

def below (z d : Nat) (v : Result) : Result :=
  match v.index with
  | none => ⟨none, v.grid, ⟨d, .miss⟩ :: v.path⟩
  | some i => ⟨some (i * 2), BitmapOps.put v.grid (right z i d) false,
      ⟨d, .split i⟩ :: v.path⟩

def probe (a : Grid) (z d : Nat) (levels : Levels) :=
  BitmapSearch.search (a z d) (levels d)

-- alloc_inner tries this order first. Only a full root word allows
-- recursion. A successful unwind clears the right child and returns
-- the left, one order at a time.
def run (a : Grid) (z : Nat) (levels : Levels) : Nat → Nat → Result
  | 0, d => limit a d
  | k + 1, d =>
    match probe a z d levels with
    | some i => hit a z d i
    | none => below z d (run a z levels k (d + 1))

def take (r : Region) (a : Grid) (z d : Nat) (levels : Levels) :=
  run a z levels (r.top + 1 - d) d

def Full (a : Grid) (z d : Nat) :=
  ∀ k, d ≤ k → ∀ i, atBit (a z k) i = true

inductive Path (r : Region) (a : Grid) (z : Nat) (levels : Levels) :
    Nat → Result → Prop where
  | limit {d} (large : r.top < d) : Path r a z levels d (limit a d)
  | hit {d i} (valid : d ≤ r.top) (found : probe a z d levels = some i) :
    Path r a z levels d (hit a z d i)
  | up {d v} (valid : d ≤ r.top) (full : probe a z d levels = none)
      (higher : Path r a z levels (d + 1) v) : Path r a z levels d (below z d v)

structure Checked (r : Region) (a : Grid) (z d : Nat) (v : Result) : Prop where
  exhausted : v.index = none ↔ Full a z d
  unchanged : v.index = none → v.grid = a
  reserved : ∀ i, v.index = some i →
    Reservation.Take a ⟨z, i, d⟩ v.grid ∧ RegionLimits.Valid r v.grid ⟨z, i, d⟩

def Law :=
  ∀ r a z d levels, Input r a z levels →
    let v := take r a z d levels
    Path r a z levels d v ∧ Checked r a z d v ∧
    ∀ other, Input r a z other → take r a z d other = v

end MVCC.TakePlan
