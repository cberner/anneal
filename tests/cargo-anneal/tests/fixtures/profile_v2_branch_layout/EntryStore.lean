-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCheckSpec
import PageBase

namespace Direct
open Spec TreeEdit TreeFlow PageLog

variable {c : Config} {s db : Store} {d : Directory} {p : Page}
  {r : Request} {rs : List Request} {out : Option Bytes}

-- A write to an existing page follows the page's directory entry.
-- Even a patch must have a fresh grant when its destination changes.
private theorem access {op : Op} (ok : Ready c d p op) :
    Live d p ∨ Fresh d p := by
  cases op with
  | buildLeaf | buildBranch | copyBranch => exact .inr ok.1
  | insert | replace | erase | redirect => exact .inl ⟨_, ok.1⟩
  | patch =>
    cases ok.1 with
    | inl fresh => exact .inr fresh
    | inr eq =>
      rw [eq]
      exact .inl ⟨_, ok.2.2.2.1⟩
  | retire => exact .inl ok

private theorem extentOf {n : Node}
    (ok : Valid c (put s p out) p n) :
    ∃ bs, out = some bs ∧ p.valid ∧ bs.length = extent c p := by
  have stored : ∃ used, storedPage c (put s p out) p used := by
    cases n with
    | leaf =>
      let ⟨_, h⟩ := ok.2.2.2.2.2
      exact ⟨_, h⟩
    | branch =>
      let ⟨_, h⟩ := ok.2
      exact ⟨_, h.2.2.2.2.1⟩
  obtain ⟨used, valid, _, tail, atPage, size, _⟩ := stored
  rw [PageLog.here] at atPage
  exact ⟨_, atPage, valid, size⟩

private theorem release {op : Op} (ok : Ready c d p op)
    (absent : expected op = none) (did : effect c s p op = some out) :
    Live d p ∧ out = none := by
  cases op <;> try cases absent
  exact ⟨ok, (Option.some.inj did).symm⟩

-- Permission is a consequence of the intermediate invariant and the
-- input grants. A backend need not check the tree or trust an encoder.
private theorem permission (ok : Ready c d r.target r.op)
    (did : effect c s r.target r.op = some out)
    (present : Present c (put s r.target out) (advance d r)) :
    Permitted c d r.target out ∧ mark out = mark (expected r.op) := by
  cases h : expected r.op with
  | none =>
    let ⟨live, gone⟩ := release ok h did
    rw [gone]
    exact ⟨live, rfl⟩
  | some node =>
    have seen : advance d r r.target = some node := by
      rw [advance, PageLog.here, h]
    obtain ⟨bs, given, valid, len⟩ := extentOf (present _ node seen)
    rw [given]
    exact ⟨⟨access ok, valid, len⟩, rfl⟩

private theorem nextTracks {σ : Type} {a : Backend σ} {x y : σ}
    (tracks : a.Tracks x d)
    (updated : a.live y = put (a.live x) r.target (mark out))
    (matchesOut : mark out = mark (expected r.op)) :
    a.Tracks y (advance d r) := by
  intro q
  rw [updated, matchesOut, advance]
  unfold put
  split
  · rfl
  · exact tracks q

private theorem realizes (wrote : PageLog.execute c s rs = some db)
    (ready : Prepared c d rs) (valid : Checked Enables c d s rs) :
    Settles c d s rs db := by
  induction rs generalizing d s with
  | nil =>
    intro σ a _ x start tracks
    have same : s = db := Option.some.inj wrote
    refine ⟨⟨x, .nil x⟩, ?_⟩
    intro y run
    cases run
    exact ⟨start.trans same, tracks⟩
  | cons r rs ih =>
    intro σ a law x start tracks
    obtain ⟨_, out, did, present, _, rest⟩ := valid
    obtain ⟨grant, matchesOut⟩ := permission ready.1 did present
    obtain ⟨⟨next, took⟩, frame⟩ := law x d r.target out tracks grant
    rw [PageLog.execute, did] at wrote
    have tail := ih wrote ready.2 rest σ a law
    have nextState : ∀ y, a.publish x r.target out y →
        a.read y = put s r.target out ∧ a.Tracks y (advance d r) := by
      intro y change
      obtain ⟨read, live⟩ := frame y change
      rw [start] at read
      exact ⟨read, nextTracks tracks live matchesOut⟩
    rw [← start] at did
    constructor
    · obtain ⟨read, live⟩ := nextState next took
      obtain ⟨z, ran⟩ := (tail next read live).1
      exact ⟨z, .step did took ran⟩
    · intro y executed
      cases executed with
      | step actual changed later =>
        rw [did] at actual
        cases Option.some.inj actual
        obtain ⟨read, live⟩ := nextState _ changed
        exact (tail _ read live).2 y later

theorem settles (checked : Verified c d s rs)
    (wrote : PageLog.execute c s rs = some db) : Settles c d s rs db :=
  realizes wrote checked.1 checked.2.1

theorem backed {ids : List Page} {post : Store → Prop}
    (committed : Commit c d s rs ids post) : Backed c d s rs ids post := by
  let ⟨ok, protect, db, wrote, present, free, frame, holds⟩ := committed
  exact ⟨ok, protect, db, wrote, present, free, frame, settles ok wrote, holds⟩

end Direct
