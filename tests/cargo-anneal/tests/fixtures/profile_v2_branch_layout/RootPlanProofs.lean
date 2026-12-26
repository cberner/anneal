-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RootPlanSpec
import PageSequence

namespace PageLog
open Spec

variable {c : Config} {d : Directory} {s db : Store} {rs : List Request}
  {h : Nat} {xs : List Entry} {vs : List View} {p : Page}

private theorem below (tracked : ∀ v, v ∈ vs → Tracked d v)
    (mem : p ∈ vs.flatMap View.pages) : ∃ n, d p = some n := by
  induction vs with
  | nil => cases mem
  | cons v vs ih =>
    rw [List.flatMap_cons] at mem
    cases List.mem_append.mp mem with
    | inl here => exact tracked v (.head _) p here
    | inr later => exact ih (fun t h => tracked t (.tail v h)) later

-- Directory agreement supplies the byte witnesses for each promoted
-- branch and each leaf. The allocated intervals supply separation even
-- when the pages occupy different numbers of base blocks.
theorem rebuild (present : Present c db (final d rs))
    (free : Disjoint (final d rs))
    (keep : ∀ q, Untouched rs q → db q = s q ∧ final d rs q = d q)
    (plan : Shape c s d rs h xs vs) :
    Rebuild c s db h xs vs ∧ ∀ v, v ∈ vs → Tracked (final d rs) v := by
  induction plan with
  | keep old live held =>
    refine ⟨.keep old (fun q hq => (keep q (held q hq)).1), ?_⟩
    intro v hv
    cases List.eq_of_mem_singleton hv
    intro p hp
    rw [(keep p (held p hp)).2]
    exact live p hp
  | leaves plan atPage =>
    refine ⟨.leaves plan ?_, ?_⟩
    · intro v hv
      let ⟨empty, saved⟩ := atPage v hv
      have ok : leaf c db v.root v.rows := present _ _ saved
      exact ⟨empty, ok.2.2.2⟩
    · intro v hv p hp
      let ⟨empty, saved⟩ := atPage v hv
      rw [View.pages, empty] at hp
      cases List.eq_of_mem_singleton hp
      exact ⟨_, saved⟩
  | join _ _ left right =>
    refine ⟨.join left.1 right.1, ?_⟩
    intro v hv
    cases List.mem_append.mp hv with
    | inl l => exact left.2 v l
    | inr r => exact right.2 v r
  | @promote _ _ vs p ks _ bounds atPage unique children =>
    have live : Tracked (final d rs) (assemble p vs) := by
      intro q hq
      cases hq with
      | head => exact ⟨_, atPage⟩
      | tail _ mem => exact below children.2 mem
    have ok : Valid c db p (.branch (vs.map View.root) ks) :=
      present _ _ atPage
    refine ⟨.promote children.1 bounds ⟨ok.2, ?_⟩, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ unique
      intro a b ha hb ne
      let ⟨_, x⟩ := live a ha
      let ⟨_, y⟩ := live b hb
      exact free _ _ _ _ x y ne
    · intro v hv
      cases List.eq_of_mem_singleton hv
      exact live

theorem roots : RootLaw := by
  intro c d s rs support free base ready
  let ⟨_, db, done, storage, disjoint, read, held⟩ :=
    law c d s rs support free base ready
  refine ⟨db, done, ?_⟩
  intro h xs vs plan
  let ⟨proof, tracked⟩ := rebuild storage disjoint held plan
  refine ⟨proof, ?_⟩
  intro tr order
  let ⟨rows, trees⟩ := Tree.packing_law.2.2 c tr s db h xs vs proof order
  refine ⟨rows, trees, ?_⟩
  intro v hv
  refine ⟨?_, ?_⟩
  · rw [Decode.reconstruct (trees v hv), ite_eq_left (Nat.lt_succ_self _)]
  · intro p hp
    let ⟨node, found⟩ := tracked v hv p hp
    exact ⟨node, read p node found⟩

end PageLog
