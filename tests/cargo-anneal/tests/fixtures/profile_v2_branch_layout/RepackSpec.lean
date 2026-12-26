-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelLiveSpec
import NeighborSpec

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

def key (p : Parent) (i : Nat) := p.a.ks[i]?

def original (p : Parent) (i : Nat) : Arm := ⟨p.number i, p.a.sum i, key p i⟩

def asks (p : Parent) (i : Nat) :=
  Event.call Site.key [p.a.rd, .word i] (opt (key p i))

def ownedBytes (k : Bytes) := Event.call Site.ownBytes [.bytes k] (.bytes k)

def saveKey (p : Parent) (i : Nat) :=
  asks p i :: match key p i with
    | some k => [ownedBytes k]
    | none => []

def preserved (p : Parent) (i : Nat) :=
  Event.call Site.preserved [p.a.rd, .word i] (elem (original p i))

def Preserved (p : Parent) (i : Nat) :=
  Trace body_123 [p.a.rd, .word i] (p.readNode i ++ saveKey p i)
    (elem (original p i))

def keepNodes (p : Parent) : Nat → Nat → List Arm
  | _, 0 => []
  | i, n+1 => original p i :: keepNodes p (i+1) n

def copies (p : Parent) : Nat → Nat → List Event
  | _, 0 => []
  | i, n+1 => preserved p i :: copies p (i+1) n

-- Only the last replacement may lack a bound. If it does, it
-- inherits the original separator at the replaced index.
def completeLast (p : Parent) (x : Arm) : Arm :=
  match x.k with
  | some _ => x
  | none => ⟨x.p, x.sum, key p p.i⟩

def adjust (p : Parent) : List Arm → List Arm
  | [] => []
  | [x] => [completeLast p x]
  | x :: y :: ys => x :: adjust p (y :: ys)

def renew (p : Parent) : List Arm → List Event
  | [] => []
  | [x] =>
    match x.k with
    | some k => [owned (some k)]
    | none => saveKey p p.i
  | x :: y :: ys => owned x.k :: renew p (y :: ys)

def room (p : Parent) (xs : List Arm) := p.n - 1 + xs.length
def slots (p : Parent) := p.n - (p.i + 1)
def before (p : Parent) := keepNodes p 0 p.i
def after (p : Parent) := keepNodes p (p.i+1) (slots p)
def children (p : Parent) (xs : List Arm) :=
  before p ++ adjust p xs ++ after p

def headCalls (p : Parent) :=
  [Event.call Site.keyWidth [] (width p.c.keyWidth), p.a.openPage, p.a.count]

def packNodes (c : Config) (xs ys : List Arm) :=
  Event.call Site.packNodes (Level.args c xs) (success (vector ys))

def Rebuild (p : Parent) (xs ys : List Arm) :=
  Trace body_122 (p.source (vector xs))
    (headCalls p ++ (copies p 0 p.i ++ (renew p xs ++
      (copies p (p.i+1) (slots p) ++ [packNodes p.c (children p xs) ys]))))
    (success (vector ys))

def Compact (c : Config) (xs : List Arm) :=
  Live c xs ∧ xs.length < 2 ^ 62

def Law : Prop :=
  ∀ p : Parent, ∀ d s, p.Live d s →
    p.Valid ∧ (∀ i, i < p.n → Preserved p i) ∧
    ∀ xs, Compact p.c xs →
      let level := children p xs
      Live p.c level ∧ 2 ≤ level.length ∧ level.length = room p xs ∧
      ∀ gs, Level.Grants p.c gs d 0 (Level.batches p.c level) →
        let result := parents p.c level gs
        Rebuild p xs result ∧ Built p.c d s level gs ∧ Compact p.c result

end TreeFlow.Repack
