-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Candidate

namespace MVCC.RegionScan
open BitmapOps TakePlan BitmapSearch
open Candidate (Miss Rejected)

-- RegionTracker is optimistic. A zero bit may be stale. A one bit
-- must exclude all blocks that could satisfy this order by splitting.
def Optimistic (a : Grid) (d : Nat) (bits : Plane) :=
  ∀ z, atBit bits z = true → Full a z d

-- Restrict mark_full to the order read again on the next retry.
def mark (bits : Plane) (z : Nat) :=
  BitmapOps.put (fun _ _ => bits) ⟨0, z, 0⟩ true 0 0

structure Probe where
  miss : Miss
  levels : List Plane

structure Plan where
  bits : Plane
  steps : List Probe
  last : List Plane

-- The regional bitmap summaries are supplied for each lookup.
-- Every rejected lookup also has its own order bitmap summaries.
inductive Scan (a : Grid) (d : Nat) (hit : Option Nat) (last : List Plane) :
    Plane → List Probe → Prop where
  | done {bits} (packed : Packed bits last) (found : search bits last = hit) :
    Scan a d hit last bits []
  | retry {bits levels m rest} (packed : Packed bits levels)
      (found : search bits levels = some m.region)
      (miss : Rejected a d m) (later : Scan a d hit last (mark bits m.region) rest) :
    Scan a d hit last bits (⟨m, levels⟩ :: rest)

def Ready (a : Grid) (d : Nat) (hit : Option Nat) (s : Plan) :=
  Optimistic a d s.bits ∧ Scan a d hit s.last s.bits s.steps

def earlier (a : Grid) (d : Nat) : Option Nat → Prop
  | none => ∀ z, Full a z d
  | some i => ∀ z, z < i → Full a z d

def misses (ts : List Probe) := ts.map fun t => t.miss.region

def regions (ts : List Probe) (hit : Option Nat) := misses ts ++ hit.toList

structure Checked (a : Grid) (d : Nat) (hit : Option Nat) (bits : Plane)
    (ts : List Probe) : Prop where
  visited : ∀ z ∈ regions ts hit, atBit bits z = false
  increasing : (regions ts hit).Pairwise (· < ·)
  rejected : ∀ t ∈ ts, Rejected a d t.miss ∧ Full a t.miss.region d
  excluded : earlier a d hit

def Law :=
  ∀ a d hit s, Ready a d hit s → Checked a d hit s.bits s.steps

end MVCC.RegionScan
