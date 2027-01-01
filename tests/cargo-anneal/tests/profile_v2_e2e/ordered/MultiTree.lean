-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiTreeSpec
import MultiStorage
import MultiGroupLaws
import UpdateWalk
import Init.RCases

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

variable {f : Bool} {w : Option Nat} {k : Bytes} {v : Option Bytes}

private theorem allRows (i : Image f w) :
    i.rows .unbounded .unbounded = Update.rows i.source := by
  unfold Image.rows
  cases i.source with
  | none => rfl
  | some t =>
    rw [Update.singleton]
    change Spec.forward i.cmp .start .past t.rows = t.rows
    have kept (zs : List Entry) : zs.dropWhile (fun e => earlier i.cmp e .start) = zs := by
      cases zs <;> rfl
    rw [Spec.forward, kept]
    induction t.rows with
    | nil => rfl
    | cons e rest ih => exact congrArg (List.cons e) ih

-- Recover the edit from the path, including the empty-tree case.
-- Update.change uses the valid output to reconstruct the rebuild,
-- frame and readback without assuming equal key and value widths.
private theorem changed {a b : Image f w} (step : TreeStep a b k v) : Changed a b k v := by
  obtain ⟨_, pre, post, prior, path⟩ := step
  have eq : Update.rows b.source = edit a.cmp k v (Update.rows a.source) := by
    cases src : a.source with
    | none =>
      rw [src, Update.Search] at path
      exact path.2
    | some t =>
      rw [src, Update.Search] at path
      obtain ⟨_, walk, _⟩ := path
      rw [Update.singleton]
      exact (MapProof.walked a.order walk).2.2.2
  exact ⟨Update.change a.order pre post eq, (allRows b).trans eq⟩

private theorem installed {a b : Image f none} (old new : Bytes)
    (step : TreeStep a b k (some new)) : Installed a b k old new := by
  have out := changed step
  refine ⟨out, ?_, Multi.law.traversal f b .unbounded .unbounded trivial trivial⟩
  intro l r rows lo hi
  rw [out.2, rows]
  exact replaceGroup a.order k old new _ _ lo hi

theorem nestedChanges : NestedChanges := by
  refine ⟨fun _ _ _ _ _ _ => changed, ?_⟩
  intro f a i k v l r key member xs ys cut start up
  have added : i.rows .unbounded .unbounded = entries ys := by
    rw [(changed up).2, start]
    exact (memberEdits a.order cut).1
  refine ⟨added, ?_⟩
  intro t sum src limit raw
  have atRoot : i.rows .unbounded .unbounded = t.rows := by
    rw [allRows, src, Update.singleton]
  have fits : (i.rows .unbounded .unbounded).length < 2 ^ 64 := by
    rw [atRoot]
    exact limit
  have rows := atRoot.symm.trans added
  refine ⟨rows, ?_, fun ds => valuesLaw _ _ _ ds fits, ?_⟩
  · unfold raw rootValue
    rw [rows, entries, List.length_map]
  intro x y pad outerStep
  refine ⟨installed _ _ outerStep, ⟨fits, ?_⟩, ?_⟩
  · intro other plan ds read
    exact Multi.law.traversal f y .unbounded .unbounded trivial trivial read plan ds
  intro j u down root depth
  have order : KeyOrder a.cfg i.cmp := by
    rw [up.1]
    exact i.order
  have erased : j.rows .unbounded .unbounded = entries xs := by
    rw [(changed down).2, ← allRows i, added]
    exact (memberEdits order cut).2
  have back : u.rows = entries xs := by
    rw [allRows, root, Update.singleton] at erased
    exact erased
  have ok := down.2.2.1
  rw [down.1, root, depth, Update.Valid, WellFormedTree] at ok
  obtain ⟨after, _, _, extra, stored, _⟩ := ok.2.2.2.2.2.2
  rw [back] at stored
  exact ⟨erased, after, extra, stored, List.take_left, fun _ => installed _ _⟩

end TableProgress.Multi.Map
