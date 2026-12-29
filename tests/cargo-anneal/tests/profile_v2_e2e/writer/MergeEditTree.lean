-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditClient

namespace MergeEdit
open Spec TreeFlow TreeEdit PageLog Update
open Hit (c row)
open SplitEdit (target after branchBytes leafBytes sep pairs)
open Direct.Example.Pages (strict)

-- Start the merge from the branch, both new leaves and the exact
-- physical store left by the split. No pages are re-encoded.
def left : View := ⟨target 2, [], [row 0 8, row 1 9]⟩
def right : View := ⟨target 3, [], [row 2 10, row 3 11]⟩
def children := [left.root, right.root]
def tree : View := ⟨target 4, children, pairs⟩
def dir : Directory :=
  put (put (put (fun _ => none) (target 2) (some (.leaf left.rows)))
    (target 3) (some (.leaf right.rows))) (target 4) (some (.branch children [sep]))

theorem tracks : Direct.Example.backend.Tracks after dir := by
  intro p
  change after.live p = Direct.mark (dir p)
  unfold after SplitEdit.gone SplitEdit.second SplitEdit.first SplitEdit.prior
    SplitEdit.publish SplitEdit.dir Hit.directory dir put
  dsimp only
  split
  · rfl
  split
  · rename_i eq
    cases p
    obtain ⟨rfl, rfl, rfl⟩ := eq
    rfl
  split
  · rfl
  · split <;> rfl

theorem entries {p : Page} {node : Node} (h : dir p = some node) :
    p = target 4 ∨ p = target 3 ∨ p = target 2 := by
  unfold dir put at h
  cases p
  split at h
  · rename_i eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact .inl rfl
  split at h
  · rename_i eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact .inr (.inl rfl)
  split at h
  · rename_i eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact .inr (.inr rfl)
  cases h

private theorem apart : Disjoint dir := by
  intro p q a b hp hq ne
  rcases entries hp with rfl | rfl | rfl <;>
    rcases entries hq with rfl | rfl | rfl <;>
    first | exact False.elim (ne rfl) | unfold separate; decide

private theorem two (i n : Nat) (small : n + 1 < 256)
    (live : (target i).valid)
    (stored : after.read (target i) = some
      (Spec.image c 0 [row n (n + 8), row (n + 1) (n + 9)] ++ List.replicate 28 0)) :
    leaf c after.read (target i) [row n (n + 8), row (n + 1) (n + 9)] := by
  refine ⟨(fun h => by cases h), (by change 2 < 65536; decide),
    .cons ?_ (.cons (fun _ h => by cases h) .nil), ?_, ?_, 0, live,
    (by change 0 < 64; decide), List.replicate 28 0, stored, ?_, ?_⟩
  · intro x mem
    cases List.eq_of_mem_singleton mem
    exact strict true (Nat.lt_succ_self n) small
  · intro x mem
    cases mem with
    | head => rfl
    | tail _ h => cases List.eq_of_mem_singleton h; rfl
  · intro x mem
    cases mem with
    | head => rfl
    | tail _ h => cases List.eq_of_mem_singleton h; rfl
  · rfl
  · exact (show 64 < 18446744073709551616 by decide)

private theorem parent :
    Spec.branch c after.read (target 4) children [sep] branchBytes := by
  refine ⟨(fun h => by cases h), (by change 1 < 65536; decide), rfl, ?_,
    ⟨Tree.Sample.valid 4 (by decide), ?_, [], rfl, ?_, ?_⟩,
    0, List.replicate 4 0, little 16 999 ++ little 16 999, rfl, rfl, rfl⟩
  · intro x mem
    cases List.eq_of_mem_singleton mem
    rfl
  · decide
  · rfl
  · decide

theorem starts : Starts c dir after.read 1 tree := by
  have a := two 2 0 (by decide) (Tree.Sample.valid _ (by decide)) rfl
  have b := two 3 2 (by decide) (Tree.Sample.valid _ (by decide)) rfl
  refine ⟨⟨Direct.Example.Pages.supported true, apart, ?_⟩, ?_, ?_⟩
  · intro p node hit
    rcases entries hit with rfl | rfl | rfl
    · cases hit
      refine ⟨?_, _, parent⟩
      intro q mem
      cases mem with
      | head => exact Tree.Sample.valid _ (by decide)
      | tail _ m =>
        cases List.eq_of_mem_singleton m
        exact Tree.Sample.valid _ (by decide)
    · cases hit; exact b
    · cases hit; exact a
  · refine ⟨[left, right], [sep], _, parent, .next ?_ ?_ (.last right),
      rfl, rfl, ?_, ?_⟩
    · intro x mem
      change x ∈ [row 0 8, row 1 9] at mem
      cases mem with
      | head => exact .inr (strict true (by decide) (by decide))
      | tail _ m => cases List.eq_of_mem_singleton m; exact .inl rfl
    · intro x mem
      change x ∈ [row 2 10, row 3 11] at mem
      cases mem with
      | head => exact strict true (by decide) (by decide)
      | tail _ m =>
        cases List.eq_of_mem_singleton m
        exact strict true (by decide) (by decide)
    · change List.Pairwise separate [target 4, target 2, target 3]
      refine .cons ?_ (.cons ?_ (.cons (fun _ mem => by cases mem) .nil))
      · intro p mem
        cases mem with
        | head => unfold separate; decide
        | tail _ m => cases List.eq_of_mem_singleton m; unfold separate; decide
      · intro p mem
        cases List.eq_of_mem_singleton mem
        unfold separate
        decide
    · intro v mem
      cases mem with
      | head => exact ⟨rfl, a⟩
      | tail _ m => cases List.eq_of_mem_singleton m; exact ⟨rfl, b⟩
  · intro p mem
    change p ∈ [target 4, target 2, target 3] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end MergeEdit
