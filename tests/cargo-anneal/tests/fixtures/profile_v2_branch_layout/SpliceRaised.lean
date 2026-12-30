-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceGrowth
import TreeCount
import WordOrder
import NarrowLimits

namespace TreeEdit.Flush.Sample
open Spec PageLog TreeFlow SpliceRun Splice
open FillBounds.Sample (item)

-- Use the previous flush's actual directory. Insert 5 between 3 and
-- 7, at the end of the last child of the left branch. That branch
-- has no slot for the new bound. The grandparent must replace 3 by 5.
noncomputable def prior := final empty seed.log
def tip (i n : Nat) : View := ⟨page i 1, [], [item n]⟩
noncomputable def first := assemble (page 4 2) [tip 0 1, tip 1 3]
noncomputable def second := assemble (page 5 2) [tip 2 7, tip 3 9]
noncomputable def top := assemble (page 6 2) [first, second]

def pair (db : Store) (i j : Nat) (l r : View) : Branch :=
  ⟨words, page i 2, (db (page i 2)).getD [], [l.root, r.root], [key j]⟩
def routes (a b : Bytes) := decide (a = b ∨ rank a < rank b)
def frame (b : Branch) (slot region order : Nat) : Frame :=
  ⟨⟨b, slot⟩, routes, false, grant region order,
    fun i => grant (region + i) order⟩
def lower (db : Store) := frame (pair db 4 1 (tip 0 1) (tip 1 3)) 1 9 3
noncomputable def upper (db : Store) := frame (pair db 6 3 first second) 0 10 2
def gap : Gap := ⟨[item 1], [item 3], [item 5], [], [item 7, item 9]⟩
noncomputable def batch (db : Store) : Batch :=
  ⟨words, [item 3, item 5], fun a _ => a, fun i => leaves (7 + i), branches, 1,
    some ⟨page 1 1, page 6 2, 999, 4, [lower db, upper db]⟩⟩

-- Name the successful output once. The commit proof supplies the
-- actual store and rules out the fallback.
noncomputable def store := (PageLog.execute words blank seed.log).getD blank

theorem shapeAfter :
    let db := store
    let b := batch db
    let up := ((lower db).action b.made).nodes
    b.plan = [[item 3], [item 5]] ∧
    up = [⟨page 9 3, stale, some (key 5)⟩] ∧
    ((upper db).routeAt up).2 = none ∧
    b.crown.nodes = [⟨page 10 2, stale, none⟩] ∧
    final prior b.log (page 10 2) =
      some (.branch [page 9 3, page 5 2] [key 5]) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem split (a b : View) (k : Nat) (h : Nat)
    (loc : prior (page h 2) = some (.branch [a.root, b.root] [key k]))
    (part : Partition words [a, b] [key k]) {n : Nat}
    (one : Image words prior n a) (two : Image words prior n b) :
    Image words prior (n + 1) (assemble (page h 2) [a, b]) := by
  refine ⟨[a, b], [key k], loc, part, rfl, rfl, ?_⟩
  intro v m
  cases m with
  | head => exact one
  | tail _ m => cases List.eq_of_mem_singleton m; exact two

theorem tips {i j a b : Nat} (lt : words.lt (key a) (key b)) :
    Partition words [tip i a, tip j b] [key a] := by
  refine .next ?_ ?_ (.last _)
  · intro _ mem
    cases List.eq_of_mem_singleton mem
    exact .inl rfl
  · intro _ mem
    rw [Tree.contents_one] at mem
    cases List.eq_of_mem_singleton mem
    exact lt

theorem divide : Partition words [first, second] [key 3] := by
  refine .next ?_ ?_ (.last _)
  · intro x m
    change x ∈ [item 1, item 3] at m
    cases m with
    | head => exact .inr (by change rank (key 1) < rank (key 3); decide)
    | tail _ m => cases List.eq_of_mem_singleton m; exact .inl rfl
  · intro x m
    change x ∈ [item 7, item 9] at m
    cases m with
    | head => change rank (key 3) < rank (key 7); decide
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      change rank (key 3) < rank (key 9)
      decide

theorem images : Image words prior 1 first ∧ Image words prior 1 second ∧
    Image words prior 2 top := by
  have one : Image words prior 1 first :=
    split _ _ 1 4 rfl (tips (by change rank (key 1) < rank (key 3); decide))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have two : Image words prior 1 second :=
    split _ _ 7 5 rfl (tips (by change rank (key 7) < rank (key 9); decide))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact ⟨one, two, split _ _ 3 6 rfl divide one two⟩

def Produced :=
  PageLog.execute words blank seed.log = some store ∧
    RemovePath.Inputs words prior store

theorem produced (grew : Grew) : Produced := by
  obtain ⟨_, _, db, run, present, free, _⟩ := grew.2
  unfold Produced store
  rw [run]
  exact ⟨rfl, fixed, free, present⟩

theorem opened (before : Produced) {i j k n m : Nat} {l r : View}
    (loc : prior (page i 2) = some (.branch [l.root, r.root] [key j]))
    (pos : k < 2) :
    (frame (pair store i j l r) k n m).p.Live prior store := by
  let ⟨_, _, present⟩ := before.2
  let ⟨used, branch⟩ := (present _ _ loc).2
  let ⟨suffix, found, _⟩ := branch.2.2.2.2.1.2.2
  refine ⟨fixed, before.2.2.1, present, loc, ?_, pos, ?_⟩
  · change store (page i 2) = some ((store (page i 2)).getD [])
    rw [found]
    rfl
  · intro _ mem
    cases List.eq_of_mem_singleton mem
    change 8 ≤ BuilderBudget.fieldLimit
    decide

theorem aligned (before : Produced) : Cursor (batch store) prior store gap := by
  have ord := WordOrder.total base
  let ⟨one, two, root⟩ := images
  have init : Starts words prior store 2 top :=
    ⟨before.2, root.tree ord before.2, root.tracked⟩
  have route : ∀ k j, routes k j = true ↔ k = j ∨ words.lt k j :=
    fun _ _ => decide_eq_true_iff
  have up : Saved words store 2 top 1 first [upper store] [] second.rows := by
    refine .child (upper store) [] first [second] .root rfl rfl rfl rfl rfl
      divide ?_ route
    intro v m
    change v ∈ [first, second] at m
    cases m with
    | head => exact one.tree ord before.2
    | tail _ m => cases List.eq_of_mem_singleton m; exact two.tree ord before.2
  refine ⟨List.cons_ne_nil _ _, rfl, rfl, (fun bad => nomatch bad), ?_,
    top, tip 1 3, init, rfl, rfl, rfl, rfl, ?_⟩
  · intro x m y later
    cases List.eq_of_mem_singleton m
    change y ∈ [item 7, item 9] at later
    cases later with
    | head => change rank (key 5) < rank (key 7); decide
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      change rank (key 5) < rank (key 9)
      decide
  · refine .child (lower store) [tip 0 1] (tip 1 3) [] up rfl rfl rfl rfl rfl
      (tips (by change rank (key 1) < rank (key 3); decide)) ?_ route
    intro v m
    change v ∈ [tip 0 1, tip 1 3] at m
    cases m with
    | head => exact ⟨rfl, before.2.2.2 _ (.leaf _) rfl⟩
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      exact ⟨rfl, before.2.2.2 _ (.leaf _) rfl⟩

theorem ready (before : Produced) : (batch store).Inputs prior store := by
  let ⟨bounds, keys⟩ := sizes (xs := [item 3, item 5]) (by decide) (by
    intro x m
    cases m with
    | head => exact ⟨3, rfl⟩
    | tail _ m => cases List.eq_of_mem_singleton m; exact ⟨5, rfl⟩) (by
      change [item 3, item 5].Pairwise (fun x y => rank x.1 < rank y.1)
      decide)
  have init : Starts words prior store 2 top := ⟨before.2,
    images.2.2.tree (WordOrder.total base) before.2, images.2.2.tracked⟩
  refine ⟨fixed, before.2.2.1, before.2.2.2, List.cons_ne_nil _ _, by decide,
    bounds, keys, (fun _ _ ka _ => ka), by decide, init.counted,
    ⟨[item 3], [item 5], [], rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro p m
    cases List.eq_of_mem_singleton m
    exact ⟨[item 3], rfl⟩
  · intro a m
    change a ∈ [lower store, upper store] at m
    cases m with
    | head => exact ⟨rfl, opened before rfl (by decide)⟩
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      exact ⟨rfl, opened before rfl (by decide)⟩
  · change [page 1 1, page 4 2, page 6 2].Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, .cons (fun _ m => nomatch m) .nil⟩
    · intro m
      rcases List.mem_cons.mp m with eq | tail
      · cases eq
      · cases List.eq_of_mem_singleton tail
    · intro m
      cases List.eq_of_mem_singleton m

theorem extra : (batch store).SupplyFits prior := by
  let ⟨f7, d8⟩ := supply.2.leaf 3 (by decide)
  let ⟨f8, d9⟩ := d8.leaf 5 (by decide)
  let ys := Repack.children (lower store).p (batch store).made
  have lifted : Narrow.BranchSuccess words (keys ys) := by
    intro _ _ x m
    change x ∈ [(Narrow.branchCount, 2)] at m
    cases List.eq_of_mem_singleton m
    exact (Narrow.branchCountChecks.2 2 (by decide)).1.mpr (by decide)
  have d10 := d9.step (Level.write (grant 9 3) ys) rfl
  let zs := Repack.children (upper store).p
    [⟨page 9 3, stale, some (key 5)⟩]
  let ⟨b10, c10, _⟩ := d10.pair zs (by decide) 5 rfl
  refine ⟨⟨f7, f8, trivial⟩, ⟨?_, ⟨b10, c10, trivial⟩, trivial⟩,
    fun bad => False.elim (Nat.lt_irrefl 1 bad)⟩
  have len : (grant 9 3).buf.length = 128 := List.length_replicate
  have space : BuilderBudget.Buffer words (page 9 3) (grant 9 3).buf 96 :=
    ⟨⟨by decide, by decide, by decide⟩, by decide, len, by rw [len]; decide,
      by rw [len]; decide⟩
  exact ⟨⟨d9.fresh 3, space⟩, lifted, trivial⟩

def Raised :=
  let b := batch store
  Produced ∧ b.Installed (page 10 2) ∧
    final prior b.log (page 10 2) =
      some (.branch [page 9 3, page 5 2] [key 5]) ∧
    Commit words prior store b.log [page 1 1, page 4 2, page 6 2] fun db =>
      Stored words (final prior b.log) db 2 (page 10 2)
        [item 1, item 3, item 5, item 7, item 9]

theorem raised (law : Preserve words (fun a _ => a)) : Raised := by
  have before := produced (grew law)
  obtain ⟨_, _, _, _, _, x, eq, installed, committed⟩ :=
    law (batch store) prior store gap rfl rfl (ready before)
      (aligned before) extra
  rw [shapeAfter.2.2.2.1] at eq
  cases eq
  exact ⟨before, installed, shapeAfter.2.2.2.2, committed⟩

end TreeEdit.Flush.Sample
