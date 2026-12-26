-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertPath
import TreeCount
import DeleteTreeSpec

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade TreeFlow.Grow

variable {c : Config} {pick : Separator} {d : Directory} {s : Store}
  {cmp : Compare} {t : View} {h : Nat}

theorem start (initial : EmptyLaw) (ord : KeyOrder c cmp) : First c := by
  intro d s q buf k v data kv space rs
  let ⟨run, protect, _, first, call⟩ :=
    initial c d s q buf k v data.1 data.2.1 data.2.2 kv space
  refine ⟨first, call, commit data run protect ?_⟩
  intro db live
  exact (At.leaf (pins := []) (xs := [(k, v)]) (p := q)
    (d := final d rs) (here _ _ _) (fun m => by cases m)
    (List.cons_ne_nil _ _)).stored ord live

theorem miss (driver : Driver.Law) (ord : KeyOrder c cmp) : Miss c := by
  refine ⟨driver.2.1 c, ?_⟩
  intro d s h v t key allow sum init root search
  have data := init.1
  let ⟨calls, found, eq⟩ := driver.2.2.2.2 c d s key allow false t sum
    v.rows.length data.1 data.2.1 data.2.2 search (fun h => by cases h)
  rw [eq rfl] at found
  refine ⟨calls, found, ?_⟩
  rw [root]
  exact init.image.stored ord data

theorem Starts.safe (init : Starts c d s h t) : Safe c d [] h t :=
  ⟨init.image, fun _ _ mem => (by cases mem), (Tree.tree_laws _ _ _ _ init.2.1).1⟩

private theorem install {r : Result} {x : Child} {rs : List Request}
    {ys : List Entry}
    (a : Forest c d [] h (returns r) (promoted r) ys)
    (finish : Root c r d x rs) :
    At c (final d rs) [] (if r.sibling.isSome then h + 1 else h) x.1 ys := by
  cases finish with
  | keep done =>
    rw [returns, done] at a
    rw [done]
    exact a.only
  | grow k y both g space =>
    rw [returns, promoted, both] at a
    rw [both]
    exact a.allocate (fun _ m => by cases m) space.1

theorem insert (limits : FillBounds.Runs) (leaf : LeafLaw) (paths : PathLaw)
    (top : InsertLaw) (ord : KeyOrder c cmp) (sep : Separates c pick) :
    Insert c pick := by
  intro d s h t a r rs ids x ts init config root path finish writes height
  subst c
  have data := init.1
  let ⟨calls, run⟩ := top _ _ a _ _ _ _ _ _ data.1 data.2.1 data.2.2
    init.counted path.plan finish
  let ⟨_, inside, ys, edit, forest⟩ := putPath limits leaf paths ord sep data
    (fun _ m => by cases m) init.safe root path
  refine ⟨calls, run, inside, commit data run.1 run.2.1 ?_⟩
  intro db live
  refine ⟨ys, edit, edit.size, ?_⟩
  unfold writes at live ⊢
  rw [SpliceRun.finalApp] at live ⊢
  exact (install forest finish).stored ord live

end TreeEdit
