-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafOutputSpec
import FlowVectorSpec

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

def opt : Option Bytes → Data
  | some key => present (.bytes key)
  | none => absent

def elem (x : Arm) := Data.fields [num x.p, .word x.sum.toNat, opt x.k]
def vector (xs : List Arm) := Data.buffer xs.length (xs.map elem)

def args (c : Config) (xs : List Arm) := [helper c, vector xs]

def Known (xs : List Arm) :=
  ∀ x, x ∈ xs.dropLast → x.k = some x.key

structure Inputs (c : Config) (xs : List Arm) : Prop where
  many : 2 ≤ xs.length
  small : xs.length < 2 ^ 63
  known : Known xs
  limits : Keys (xs.dropLast.map Arm.key)
  pages : childrenValid (xs.map Arm.p)
  fixed : Width c.keyWidth (xs.dropLast.map Arm.key)

def right (xs : List Arm) : Arm :=
  xs.getLast?.getD ⟨⟨0,0,0⟩, 0, none⟩

def separator (x : Arm) :=
  Event.call Site.bound [elem x] (.bytes x.key)

def Bound (x : Arm) := Trace body_125 [elem x] [] (.bytes x.key)

noncomputable def bytes (xs : List Arm) := (xs.map Arm.key).flatten.length

noncomputable def size (c : Config) (xs : List Arm) :=
  branchSize xs.length (bytes xs) c.keyWidth.isSome

def cut (c : Config) (xs : List Arm) :=
  2 ≤ xs.length ∧ (c.pageSize < size c xs ∨ 65535 < xs.length)

noncomputable def cost (c : Config) (xs : List Arm) :=
  Event.call Site.requiredBranch
    [.word xs.length, .word (bytes xs), width c.keyWidth] (.word (size c xs))

-- A new child charges the separator of its predecessor. A cut still
-- checks those bytes but does not store that separator on either page.
noncomputable def scans (c : Config) : List Arm → List Arm → List Event
  | _, [] => []
  | xs, x :: ys =>
    separator (right xs) :: .call Site.keyWidth [] (width c.keyWidth) ::
      cost c xs :: scans c (if 2 ≤ xs.length ∧
        (c.pageSize < size c xs ∨ 65535 < xs.length)
        then [x] else xs ++ [x]) ys

noncomputable def inspect (c : Config) (xs : List Arm) : List Event :=
  .call Site.pageSize [allocator c] (.word c.pageSize) ::
    match xs with
    | [] => []
    | x :: ys => scans c [x] ys

def ready (c : Config) (all : List Arm) (rs : List Data) (out : Data) :=
  Run body_124 out 34 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs)])

end TreeFlow.Level
