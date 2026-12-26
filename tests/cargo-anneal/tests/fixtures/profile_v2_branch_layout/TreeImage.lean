-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEditSpec
import Decode
import CascadeHeld
import LevelLive

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade

-- Separate the topology proof from the byte proof. A branch records
-- its exact ordered sequence of children, each one level shorter.
-- There is no distinctness or storage assumption in this predicate.
def Image (c : Config) (d : Directory) : Nat → View → Prop
  | 0, t => t.below = [] ∧ d t.root = some (.leaf t.rows)
  | h + 1, t =>
    ∃ vs ks, d t.root = some (.branch (vs.map View.root) ks) ∧
      Partition c vs ks ∧ t.rows = contents vs ∧
      t.below = vs.flatMap View.pages ∧
      ∀ v, v ∈ vs → Image c d h v

variable {c : Config} {d e : Directory} {s : Store}
  {h : Nat} {t v : View} {p : Page} {vs : List View} {ks : List Bytes}

theorem Image.atRoot (a : Image c d h t) : Held d t.root := by
  cases h with
  | zero => exact ⟨_, a.2⟩
  | succ h =>
    let ⟨_, _, loc, _⟩ := a
    exact ⟨_, loc⟩

theorem childPage (eq : t.below = vs.flatMap View.pages) (mem : v ∈ vs)
    (here : p ∈ v.pages) : p ∈ t.pages :=
  List.Mem.tail _ (eq.symm ▸ Tree.member.mpr ⟨v, mem, here⟩)

theorem Image.tracked (a : Image c d h t) : Tracked d t := by
  induction h generalizing t with
  | zero =>
    intro p hp
    rw [View.pages, a.1] at hp
    cases List.eq_of_mem_singleton hp
    exact a.atRoot
  | succ h ih =>
    intro p hp
    cases hp with
    | head => exact a.atRoot
    | tail _ rest =>
      let ⟨vs, _, _, _, _, below, sub⟩ := a
      rw [below] at rest
      let ⟨v, mem, loc⟩ := Tree.member.mp rest
      exact ih (sub v mem) p loc

theorem Image.frame (a : Image c d h t) (same : ∀ p, p ∈ t.pages → e p = d p) :
    Image c e h t := by
  have root := same _ (List.Mem.head _)
  induction h generalizing t with
  | zero => exact ⟨a.1, root.trans a.2⟩
  | succ h ih =>
    let ⟨vs, ks, loc, part, rows, below, sub⟩ := a
    refine ⟨vs, ks, root.trans loc, part, rows, below, ?_⟩
    intro v mem
    have frame : ∀ p, p ∈ v.pages → e p = d p :=
      fun p hp => same p (childPage below mem hp)
    exact ih (sub v mem) frame (frame _ (List.Mem.head _))

theorem Image.ofLeaf {xs : List Entry} (a : Image c d h t)
    (loc : d t.root = some (.leaf xs)) : h = 0 ∧ t.rows = xs := by
  cases h with
  | zero =>
    have eq := a.2.symm.trans loc
    cases eq
    exact ⟨rfl, rfl⟩
  | succ h =>
    let ⟨_, _, bad, _⟩ := a
    cases bad.symm.trans loc

theorem Image.ofBranch {ps : List Page} (a : Image c d h t)
    (loc : d t.root = some (.branch ps ks)) :
    ∃ k vs, h = k + 1 ∧ vs.map View.root = ps ∧ Partition c vs ks ∧
      t.rows = contents vs ∧ t.below = vs.flatMap View.pages ∧
      ∀ v, v ∈ vs → Image c d k v := by
  cases h with
  | zero => cases a.2.symm.trans loc
  | succ k =>
    let ⟨vs, js, found, part, rows, below, sub⟩ := a
    cases found.symm.trans loc
    exact ⟨k, vs, rfl, rfl, part, rows, below, sub⟩

theorem found {node : Node} (data : Present c s d) (live : Held d p)
    (read : readPage c s p = some node) : d p = some node := by
  let ⟨stored, loc⟩ := live
  have ok := data _ _ loc
  have decoded : readPage c s p = some stored := by
    cases stored with
    | leaf xs => exact Decode.leaf ok
    | branch ps ks =>
      let ⟨valid, _, a⟩ := ok
      exact Decode.branch a valid
  exact loc.trans (decoded.symm.trans read)

theorem Starts.image (a : Starts c d s h t) : Image c d h t := by
  induction h generalizing t with
  | zero =>
    let ⟨base, tree, tracked⟩ := a
    exact ⟨tree.1, found base.2.2 (tracked _ (List.Mem.head _)) (Decode.leaf tree.2)⟩
  | succ h ih =>
    let ⟨base, tree, tracked⟩ := a
    let ⟨vs, ks, _, node, part, rows, below, _, sub⟩ := tree
    have held := tracked _ (List.Mem.head _)
    refine ⟨vs, ks, found base.2.2 held (Decode.branch node ?_), part,
      rows, below, ?_⟩
    · intro p hp
      let ⟨v, mem, eq⟩ := Level.origin hp
      subst p
      exact Cascade.valid base.2.2
        (tracked _ (childPage below mem (List.Mem.head _)))
    · intro v mem
      exact ih ⟨base, sub v mem, fun p hp => tracked p (childPage below mem hp)⟩

end TreeEdit
