-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveRepairSpec
import EntryPrimitiveBuild

namespace Direct.Primitive
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath

private theorem sized (f : Feed) (e : Directory) (c : Config) (b : Parts)
    (n : Nat) : Ensures (finish f e c b n) (fun z => z.1.Allowed c e b) := by
  apply selects
  · intro _
    apply fetches
    intro x head
    apply needs
    intro tail
    apply gives
    change b.nodes = [x]
    cases nodes : b.nodes with
    | nil => rw [nodes] at head; cases head
    | cons a more =>
      rw [nodes] at head tail
      cases head
      exact congrArg (List.cons x) tail
  intro keys
  apply selects
  · exact fun under => gives ⟨keys, under⟩
  intro full
  apply needs
  intro room
  exact gives ⟨keys, Nat.le_of_not_lt full, room⟩

private theorem joined (f : Feed) (pick : Separator) (d : Directory)
    (s : Store) (e : Directory) (w : Parent) (p : Page) (group : Cuts.Group)
    (n : Nat) : Ensures (inner f d s e w group n)
      (fun z => z.1.Allowed pick w p d s e group.reply) := by
  apply fetches
  intro page saved
  apply fetches
  intro b entry
  apply needs
  intro keys
  let parts := (Pair.mk w page b.1 b.2).join group.nodes
  apply thenGives (branches f e w.c parts n)
  intro z room
  let built := z.1.branch parts
  apply thenGives (sized f (final e built.2) w.c (w.rebuilt built.1) z.2)
  intro last fit
  exact gives ⟨rfl, branch entry, saved, keys, room, fit⟩

private theorem neighborsRead (f : Feed) (pick : Separator) (d : Directory)
    (s : Store) (e : Directory) (w : Parent) (p : Page) (j : Job) (n : Nat) :
    Ensures (near f pick d s e w j n)
      (fun z => z.1.Allowed pick w p d s e (.leaf j)) := by
  apply fetches
  intro page saved
  apply fetches
  intro ys entry
  let l := neighbors w j page
  apply selects
  · intro big
    apply needs
    intro room
    let written := Request.mk l.q (.buildLeaf j.buffer (l.cut.survivorsOf j.xs))
    apply thenGives (sized f (PageLog.advance e written) l.c l.exchanged (n + 1))
    intro last fit
    exact gives ⟨rfl, leaf entry, saved, big, room, fit⟩
  intro small
  apply needs
  intro valid
  let xs := together l j.xs ys
  apply thenGives (leaves f pick e l.c xs n)
  intro z room
  let built := z.1.leaf xs z.2.1
  apply thenGives (sized f (final e built.2) l.c (w.rebuilt built.1) z.2.2)
  intro last fit
  exact gives ⟨rfl, leaf entry, saved, small, valid.1, valid.2.1, valid.2.2, room, fit⟩

theorem repaired (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (e : Directory) (w : Parent) (p : Page) (n : Nat) (r : Reply) :
    Ensures (repair f pick d s e w p n r)
      (fun z => z.1.Allowed pick w p d s e r) := by
  cases r with
  | tree q =>
    apply needs
    intro space
    exact gives ⟨rfl, space⟩
  | empty =>
    apply thenGives (sized f e w.c w.without n)
    intro z fit
    exact gives ⟨rfl, fit⟩
  | leaf j => exact neighborsRead f pick d s e w p j n
  | child x => exact joined f pick d s e w p (.child x) n
  | branch b => exact joined f pick d s e w p (.branch b) n

end Direct.Primitive
