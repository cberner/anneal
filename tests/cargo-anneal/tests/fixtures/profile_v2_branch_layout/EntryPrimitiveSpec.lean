-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReadsSpec
import EntryCutsSpec

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit

-- A successful transaction supplies reads in s. Seek receives the same
-- page number and full bytes plus the key and the branch/leaf flag.
-- Reservations are indexed from zero in call order, by requested size.
-- A lookup of an unused grant imposes no condition and consumes no slot.
structure Feed where
  seek : Page → Bytes → Bytes → Bool → Option (Nat × Bool)
  owns : Page → Bool
  reserve : Nat → Nat → Rebuild.Grant

-- A partial computation expressed in terms of its continuation. This
-- permits branching on logical tests without assuming decidability.
-- Success asks only for progress. Returns quantifies over all tests
-- of the output, including equality with the computed witness.
abbrev Action (α : Type) := (α → Prop) → Prop

def Success {α : Type} (a : Action α) := a (fun _ => True)
def Returns {α : Type} (a : Action α) (x : α) := ∀ post, a post ↔ post x

def give {α : Type} (x : α) : Action α := fun post => post x

def need {α : Type} (p : Prop) (a : Action α) : Action α :=
  fun post => p ∧ a post

def select {α : Type} (p : Prop) (yes no : Action α) : Action α :=
  fun post => (p ∧ yes post) ∨ (¬p ∧ no post)

def nextWith {α β : Type} (a : Action α) (f : α → Action β) : Action β :=
  fun post => a fun x => f x post

def fetch {α β : Type} (input : Option α) (f : α → Action β) : Action β :=
  match input with
  | none => fun _ => False
  | some x => f x

def leafAt (d : Directory) (p : Page) : Option (List Entry) :=
  match d p with
  | some (.leaf xs) => some xs
  | _ => none

def branchAt (d : Directory) (p : Page) : Option (List Page × List Bytes) :=
  match d p with
  | some (.branch ps ks) => some (ps, ks)
  | _ => none

-- Use exactly the extrema of the two groups about to be separated.
def boundary (pick : Separator) (l r : List Entry) : Action Bytes :=
  fetch l.getLast? fun a =>
  fetch r.head? fun b =>
    give (pick a.1 b.1)

def Sought (f : Feed) (k : Bytes) (hit : Bool) : Driver.Search → Prop
  | .stop p page _ i _ _ => f.seek p page k false = some (i, hit)
  | .frame p page _ _ i sub _ =>
    (∃ found, f.seek p page k true = some (i, found)) ∧ Sought f k hit sub

-- On a miss the driver never asks for a writable page. The unused
-- fields of Search have no effect on its report or lookup.
def miss (f : Feed) (d : Directory) (s : Store) (c : Config) :
    Nat → Page → Bytes → Action Driver.Search
  | 0, p, k =>
    fetch (s p) fun page =>
    fetch (leafAt d p) fun xs =>
    fetch (f.seek p page k false) fun pos =>
    need (pos.2 = false ∧ pos.1 ≤ xs.length)
      (give (.stop p page xs pos.1 p false))
  | h + 1, p, k =>
    fetch (s p) fun page =>
    fetch (branchAt d p) fun b =>
    fetch (f.seek p page k true) fun pos =>
    fetch (b.1[pos.1]?) fun q =>
    nextWith (miss f d s c h q k) fun child =>
      give (.frame p page b.1 b.2 pos.1 child Dispatch.unit)

def MissLaw :=
  ∀ f d s c h p k, Success (miss f d s c h p k) →
    ∃ t, Returns (miss f d s c h p k) t ∧
      t.Open d s false ∧ t.p = p ∧ Sought f k false t

end Direct.Primitive
