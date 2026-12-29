-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitLayout
import UpdateMerge

namespace Hit
open WriterPage (page readPage fromTable)
open Spec Dispatch TreeFlow TreeEdit PageLog Update
open Direct.Example (backend Cache)

-- The store contains exactly the leaf lent by service 47. The two
-- equal values make the delayed release index independently observable.
def row (k v : Nat) : Entry := (little 8 k, little 8 v)
def rows := [row 0 8, row 1 9, row 2 9]
def tree : View := ⟨page, [], rows⟩
def directory (xs : List Entry) : Directory :=
  PageLog.put (fun _ => none) page (some (.leaf xs))
def dir := directory rows
def db : Store := PageLog.put (fun _ => none) page (some image)
def held : Cache := ⟨db, fun p => Direct.mark (dir p), true⟩
def pick : Separator := fun a _ => a
def supply : Feed.Supply := ⟨fun _ => true, fun _ _ => ⟨page, []⟩⟩

theorem three (s : Store) (v : Nat)
    (read : s page = some (Spec.image c 0 [row 0 8, row 1 v, row 2 9] ++
      List.replicate 12 0)) :
    leaf c s page [row 0 8, row 1 v, row 2 9] := by
  refine ⟨(fun h => by cases h), (by change 3 < 65536; decide), ?_, ?_, ?_, 0,
    Tree.Sample.valid _ (by decide), (by change 0 < 64; decide),
    List.replicate 12 0, ?_, ?_, ?_⟩
  · refine .cons ?_ (.cons ?_ (.cons (fun _ h => by cases h) .nil))
    · intro item mem
      cases mem with
      | head =>
        exact Direct.Example.Pages.strict true (i := 0) (j := 1) (by decide) (by decide)
      | tail _ m =>
        cases List.eq_of_mem_singleton m
        exact Direct.Example.Pages.strict true (i := 0) (j := 2) (by decide) (by decide)
    · intro item mem
      cases List.eq_of_mem_singleton mem
      exact Direct.Example.Pages.strict true (i := 1) (j := 2) (by decide) (by decide)
  · intro x mem
    change x ∈ [little 8 0, little 8 1, little 8 2] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · intro x mem
    change x ∈ [little 8 8, little 8 v, little 8 9] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · exact read
  · rfl
  · exact (show 64 < 18446744073709551616 by decide)

theorem valid : leaf c db page rows := three db 9 rfl

private theorem only {xs p a} (h : directory xs p = some a) :
    p = page ∧ a = .leaf xs := by
  unfold directory PageLog.put at h
  split at h
  · rename_i eq
    cases p
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · cases h

theorem onLeaf {xs s} (valid : leaf c s page xs) :
    Starts c (directory xs) s 0 ⟨page, [], xs⟩ := by
  refine ⟨⟨Direct.Example.Pages.supported true, ?_, ?_⟩, ⟨rfl, valid⟩, ?_⟩
  · intro p q _ _ a b ne
    exact False.elim (ne ((only a).1.trans (only b).1.symm))
  · intro p a hit
    obtain ⟨rfl, rfl⟩ := only hit
    exact valid
  · intro p h
    cases List.eq_of_mem_singleton h
    exact ⟨.leaf xs, rfl⟩

theorem starts : Starts c dir db 0 tree := onLeaf valid

noncomputable def job : RemovePath.Job :=
  ⟨⟨c, page, image, [1], page⟩, rows, true, true, true, []⟩
def root : Rebuild.Grant := ⟨page, []⟩
noncomputable def action :=
  Direct.Primitive.delete (supply.input c compareWords) pick dir db c 0 page key true

theorem submit (post : RemovePath.Job × Direct.Cuts.Path × Rebuild.Grant → Prop)
    (ok : post (job, .leaf, root)) : action post := by
  refine ⟨⟨rfl, rfl⟩, ?_, ok⟩
  intro _ h
  cases h

end Hit
