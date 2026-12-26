-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SearchPathSpec

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

structure Hop where
  parent : Parent
  after : Data

namespace Hop

def entry (h : Hop) := Data.fields [h.parent.a.old, .word h.parent.i]

def apply (h : Hop) (c : Config) (before : Data) :=
  applyResult c h.parent.parent h.parent.a.page h.parent.i before h.after

end Hop

-- The saved path is root first. The callers consume it leaf first.
def saved (hs : List Hop) := (hs.map Hop.entry).reverse
def path (hs : List Hop) := Data.vector (saved hs)
def length (hs : List Hop) :=
  Event.call Site.pathLength [path hs] (.word hs.length)

def step (hs : List Hop) (i : Nat) (h : Hop) :=
  Event.call Site.pathStep [path hs, .word (hs.length - (i + 1))] h.entry

def roll (c : Config) (hs : List Hop) : List Hop → Nat → Data → List Event
  | [], _, _ => []
  | h :: more, i, res =>
    length hs :: step hs i h :: h.apply c res :: roll c hs more (i + 1) h.after

def top : List Hop → Data → Data
  | [], res => res
  | h :: hs, _ => top hs h.after

def lengthBound (hs : List Hop) :=
  hs.length < 2 ^ 64 ∧ ∀ h, h ∈ hs → Returned h.after

def indexed (hs : List Hop) :=
  (saved hs).length = hs.length ∧
    ∀ i h, hs[i]? = some h → (saved hs)[hs.length - (i + 1)]? = some h.entry

def Tail (c : Config) (hs : List Hop) (res : Data) (n : Nat) :=
  length hs :: roll c hs hs 0 res ++ [finish c (top hs res) n]

def DeleteArgs (a : Cut) (hs : List Hop) (old : Data) (allow : Bool) :=
  Dispatch.pack [(1, helper a.c), (2, a.old), (3, path hs), (4, a.ix),
    (5, boolean allow), (1000, old)]

def Skip (a : Cut) (hs : List Hop) (old : Data) (allow : Bool) :=
  Run body_3 (success unit) 0 (DeleteArgs a hs old allow) []

def Bulk (a : Cut) (hs : List Hop) (p : Page) (sum n : Nat) (allow own : Bool) :=
  let old := present (header p sum n)
  let res := a.completed (many a.ids) allow own a.choice
  let start := Event.call Site.deleteIndexes
    [helper a.c, a.old, a.ix, boolean allow] (success res)
  Run body_3 (success unit) 0 (DeleteArgs a hs old allow)
    (start :: Tail a.c hs res (n - a.ids.length))

def popped := success (.fields [guard 10, guard 11])

def Pop (a : Single) (hs : List Hop) (p : Page) (sum n : Nat) (own : Bool) :=
  let old := present (header p sum n)
  let res := a.a.completed (one a.i) true own a.a.choice
  let start := Event.call Site.removeAt (a.input true true)
    (a.output true own true a.a.choice)
  let args := [(1, helper a.c), (2, a.a.old), (3, path hs), (4, Data.word a.i),
    (1000, old)]
  Run body_11 popped 0 (Dispatch.pack args) (start :: Tail a.c hs res (n - 1))

def CursorLaw : Prop :=
  ∀ hs, lengthBound hs → indexed hs ∧
    (∀ (a : Cut) old allow, a.ids = [] → Skip a hs old allow) ∧
    ∀ (a : Cut) d s xs p sum n, Supported a.c → Disjoint d → Present a.c s d →
      d a.p = some (.leaf xs) → s a.p = some a.page → a.ids ≠ [] →
      Legal xs.length a.ids → xs.length ≤ n →
      a.Execution ∧ a.ids.length ≤ n ∧
      (∀ allow own, Bulk a hs p sum n allow own) ∧
      ∀ i, a.ids = [i] →
        let x : Single := ⟨a.c, a.p, a.page, i, a.q⟩
        x.Execution ∧ 0 < n ∧ ∀ own, Pop x hs p sum n own

end TreeFlow.Driver
