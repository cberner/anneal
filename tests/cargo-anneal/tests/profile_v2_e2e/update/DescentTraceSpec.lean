-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentSpec

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

def cuts (hit : Bool) : Driver.Search → List Nat
  | .stop .. => if hit then [191, 181, 180] else [191, 181]
  | .frame _ _ _ _ _ child _ => 191 :: 190 :: cuts hit child

def Subcall.frames : Subcall → List Nat
  | .idle => []
  | .put _ _ entries => entries.map fun _ => 183
  | .miss t => cuts false t
  | .cut _ route => cuts true route.search

-- Observe the slot before the return instruction consumes it. Keep
-- a missing slot in the trace, so that it cannot hide an extra frame.
def capture (fixed : Bool) (e : Engine σ) (a : Layout σ) (edge : σ × σ) :
    Option (Nat × Option Data) := do
  let f ← e.active edge.1
  if e.depth edge.1 == e.depth edge.2 + 1 &&
      [183, 191, 181, 180, 190].any (fun n => f.defId == native fixed n) then
    some (f.defId, a.reg edge.1 0)
  else none

-- Chronological returns run from the leaf up to the root. The
-- continuations below consume the outermost result first. Check
-- both the exact sequence of frame identities and all payloads.
def Slots (fixed : Bool) (d : Subcall) (calls : List (Nat × Option Data))
    (ys : List Data) :=
  calls.map Prod.fst = d.frames.map (native fixed) ∧
    calls.map Prod.snd = ys.map some

def Recorded (fixed : Bool) (e : Engine σ) (a : Layout σ) (d : Subcall)
    (path : List (σ × σ)) (ys : List Data) :=
  Slots fixed d (path.filterMap (capture fixed e a)).reverse ys

-- Interpreting nested returns here uses neither the proposed result
-- register nor the planned requests. The caller must receive the
-- same value that the outermost recursive frame actually returned.
def Delivery (fixed : Bool) (c : Config) (k : Bytes) (e : Engine σ)
    (a : Adapter σ τ) (d : Subcall) (path : List (σ × σ)) (dst : Nat) (y : σ) :=
  ∃ ys, Recorded fixed e a.abi d path ys ∧
    a.abi.reg y dst = ys.head? ∧ d.Runs fixed c k ys (path.flatMap a.published)

end Update.Descent
