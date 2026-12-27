-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySuccessSpec
import EntryPrimitiveInsert
import EntryPrimitiveDelete
import EntryVisibility

namespace Direct.Primitive
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.RemovePath

theorem law : Law := ⟨ofInsert, ofDelete, ofMiss⟩

private theorem released {c d s rs ids post} (ok : Backed c d s rs ids post)
    (stable : ∀ db cache, Observes c (final d rs) db cache → post db → post cache) :
    Released c s rs post := by
  obtain ⟨start, finish⟩ := visibility.2 _ _ _ _ _ _ ok
  refine ⟨start, ?_⟩
  intro xs ys steps flush
  obtain ⟨db, _, done, same⟩ := finish xs ys steps flush
  exact stable _ _ same done

variable {byte : Bool} {c : Config} {b : Instance} {pick : Separator}

theorem inserting (body : InsertBytes b c pick) (op : Inserted byte b c pick) :
    Inserting byte b c pick := by
  intro σ a x d h t f sum k v s contract live start run
  obtain ⟨w, g, returned, path, space, cfg, root, right, key, value, check, read⟩ :=
    ofInsert f pick d s c h t.root sum k v run
  let u := w.up
  let z := u.install g
  obtain ⟨put, grant, _, _, _, _, _, _, calls, wrote⟩ :=
    (op σ a x d contract live).2 h t w g start cfg root right path space
  obtain ⟨_, _, _, _, _, ok⟩ := body.2 d s h t u.a u.r u.rs u.ids z.1 z.2
    start cfg root put grant
  refine ⟨w, g, returned, read, root, check, key, value, calls.2, ?_⟩
  rw [← key, ← value]
  refine ⟨wrote, released ok ?_⟩
  intro db cache same valid
  obtain ⟨ys, edit, length, tree⟩ := valid
  exact ⟨ys, edit, length, same.2.1 _ _ _ tree⟩

theorem deleting (body : DeleteKey b c pick) (op : Deleted byte b c pick) :
    Deleting byte b c pick := by
  intro σ a x d h t f sum k allow s contract live start
  obtain ⟨absent, present⟩ := op.2 σ a x d contract live
  constructor
  · intro run
    obtain ⟨path, returned, opened, root, read⟩ := ofMiss f d s c h t.root k run
    obtain ⟨calls, wrote⟩ := absent h t path k allow sum start root opened
    refine ⟨path, returned, read, root, ?_⟩
    rw [← root]
    exact ⟨calls.2, wrote⟩
  · intro depth run
    obtain ⟨j, w, g, returned, path, space, cfg, root, single, mode, _, hit, reads⟩ :=
      ofDelete f pick d s c h t.root k allow run
    let u := w.up j
    let z := Cuts.install g u.r
    obtain ⟨erase, install, _, calls, guard⟩ :=
      present h t j w g sum k start cfg root depth single hit path space
    obtain ⟨_, _, _, _, _, _, _, _, _, ok⟩ :=
      body.2.2 j d s h t u.t u.hs u.r u.rs u.ids sum z.1 z.2 k
        start cfg root depth single hit erase install
    refine ⟨j, w, g, returned, reads, root, mode, calls.2, guard, released ok ?_⟩
    intro db cache same valid
    obtain ⟨ys, removed, drop, size, after⟩ := valid
    exact ⟨ys, removed, drop, size, same.2.2 _ _ _ after⟩

end Direct.Primitive
