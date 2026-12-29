-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec
import FrameStackSpec

namespace Update.Frame
open Spec Dispatch Trusted.MirAst

-- Swap the two spellings of the byte copy. This is a bijection even
-- on scripts naming the wrong operation. The caller-provided bytes
-- and effect are untouched.
def twin : CoreCallOp → CoreCallOp
  | .vec (.fromSlice (.int .i8 false) true) => .sliceToVecBytes
  | .sliceToVecBytes => .vec (.fromSlice (.int .i8 false) true)
  | op => op

def other : Input → Input
  | .core op args v => .core (twin op) args v
  | input => input

def mirror : Action → Action
  | .supply x => .supply (other x)
  | a => a

def Start.otherProfile (x : Start) :=
  { x with inputs := x.inputs.map other }

-- Relabel the direct edges back to the controller numbering. Unmatched
-- calls receive an index outside that program. The proof compares
-- every block including targets, arguments and cleanup flags.
private def atEight (i n a b c d e f g h : Nat) : Option Nat :=
  if i == a then some n else if i == b then some (n + 1)
  else if i == c then some (n + 2) else if i == d then some (n + 3)
  else if i == e then some (n + 4) else if i == f then some (n + 5)
  else if i == g then some (n + 6) else if i == h then some (n + 7)
  else none

def locate (i offset : Nat) : List Nat → Nat
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    match atEight i offset a b c d e f g h with
    | some j => j
    | none => locate i (offset + 8) rest
  | tail => offset + tail.idxOf i

def back (slots : List Nat) (i : Nat) :=
  if i < 227 then locate i 0 slots else 198

def insertTB (byte : Bool) :=
  if byte then renumber (back byteSlots) WriteMir.body_99
  else renumber (back wordSlots) WriteMir.body_137

def SameRuns (seq tb : Body) :=
  (∀ v actions pc s, Runs seq v actions pc s ↔ Runs tb v (actions.map mirror) pc s) ∧
    ∀ start out, Executes ⟨seq, start⟩ out ↔ Executes ⟨tb, start.otherProfile⟩ out

def Transfer : Prop :=
  (∀ byte, SameRuns (Direct.Path.insert byte) (insertTB byte)) ∧
  ∀ byte prior d db t base a right ids rs ps,
    Issued byte prior d db t base a right ids rs ps →
      ∀ ys, Reports ps ys ↔ Reports
        (ps.map fun p => ⟨insertTB byte, p.start.otherProfile⟩) ys

end Update.Frame
