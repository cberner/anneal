-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProgressEditSpec
import TableApiEdit
import EntryPrimitiveInsert
import EntryPrimitiveDelete

namespace TableProgress
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog Update

private theorem missDepth (f : Direct.Primitive.Feed) (d : Directory) (s : Store)
    (c : Config) (h : Nat) (p : Page) (k : Bytes) :
    Direct.Primitive.Ensures (Direct.Primitive.miss f d s c h p k)
      (fun t => (visits t).length = h + 1) := by
  open Direct.Primitive in
    induction h generalizing p with
    | zero =>
      rw [miss]
      apply fetches; intro page _
      apply fetches; intro xs _
      apply fetches; intro pos _
      apply needs; intro _
      exact gives rfl
    | succ n ih =>
      rw [miss]
      apply fetches; intro page _
      apply fetches; intro xs _
      apply fetches; intro pos _
      apply fetches; intro q _
      apply thenGives (ih q); intro t depth
      exact gives (congrArg Nat.succ depth)

variable {f : Bool} {c : Config} {cmp : Compare} {pick : Separator} {b : Direct.Instance}

theorem validation : Validation := by
  intro f k v tk tv c root
  have proof := (TableApi.insert tk tv c root Point.absent).1
  refine ⟨proof, ?_⟩
  have test : Fits k v ∨ ∃ e, TableApi.checkedSize k.length v.length = Point.err e := by
    unfold Fits TableApi.checkedSize
    by_cases big : TableApi.maxValue < v.length
    · rw [ite_eq_left big]; exact .inr ⟨_, rfl⟩
    rw [ite_eq_right big]
    by_cases long : TableApi.maxValue < k.length
    · rw [ite_eq_left long]; exact .inr ⟨_, rfl⟩
    rw [ite_eq_right long]
    by_cases pair : TableApi.maxPair < v.length + k.length
    · rw [ite_eq_left pair]; exact .inr ⟨_, rfl⟩
    rw [ite_eq_right pair]; exact .inl rfl
  rcases test with ok | ⟨e, failed⟩
  · exact .inl ok
  exact .inr ⟨e, failed, fun name => (proof.2 name e).1⟩

private theorem applied {k v} (tk : Point.typed f k) (tv : Point.typed f v)
    (fits : Fits k v) (root old) : Applied f c root k v old :=
  let proof := TableApi.insert tk tv c root old
  ⟨proof, fun name => (proof.2 name).1 fits⟩

private theorem add (available : Feed.Adds f c cmp pick b (Output f c cmp)) :
    Add f c cmp pick b := by
  intro σ a x d contract tracks h t supply sum k v valid limits size tk tv fits room before old
  obtain ⟨w, g, returned, cfg, page, stamp, key, value, _, issued⟩ :=
    available σ a x d contract tracks h t supply sum k v valid limits size room
  obtain ⟨_, _, depth, rfl⟩ := Direct.Primitive.insertEnsures (supply.input c cmp) pick
    d (a.read x) c h t.root sum k v (· = (w, g)) ((returned _).mpr rfl)
  obtain ⟨ps, _, _, _, _, ⟨i, ran⟩, finish⟩ := issued
  obtain ⟨requests, result, _, held, published⟩ := finish i ran
  obtain ⟨_, _, _, inner, _, _, _, _, outer⟩ := result
  have writes := ran.2.2
  rw [requests] at writes
  rw [key] at held
  rw [key, value] at published
  exact ⟨w, g, ps, i, returned, depth.1, cfg, page, key, value, stamp, ran.1, writes,
    ⟨_, inner, outer, applied tk tv fits _ _⟩, held, published⟩

private theorem cut (available : Feed.Removes f c cmp pick b (Output f c cmp)) :
    Cut f c cmp pick b := by
  intro σ a x d contract tracks h t supply k sum valid tk limits hit room n before
  obtain ⟨j, w, g, returned, root, _, issued⟩ :=
    available σ a x d contract tracks h t supply k sum valid tk limits hit room
  obtain ⟨_, _, depth, rfl⟩ := Direct.Primitive.deleteEnsures (supply.input c cmp) pick
    d (a.read x) c h t.root k true (· = (j, w, g)) ((returned _).mpr rfl)
  obtain ⟨_, _, _, _, _, route, _, _, _, _, _, ⟨r, ran⟩, finish⟩ := issued
  obtain ⟨changes, _, suffix, _, _, result, held, _, pending, published⟩ := finish r ran
  obtain ⟨_, _, _, inner, _, _, _, _, outer⟩ := result
  have writes := ran.2.2.1
  rw [changes, suffix] at writes
  exact ⟨j, w, g, route, _, r, returned, depth.1, root, ran.1, writes, ran.2.2.2,
    ⟨_, inner, outer, TableApi.remove _ _ _ _ _⟩, held, pending, published⟩

private theorem calls {ins del} (runs : Executes f c cmp pick ins del) :
    Calls f c cmp pick ins del := by
  have proof := runs (Output f c cmp) (fun _ _ _ _ _ _ _ _ _ out => out)
  obtain ⟨_, _, _, empty, first⟩ := proof.1.2.2.1
  obtain ⟨adds, cuts, misses⟩ := proof.1.2.2.2
  refine ⟨add adds, cut cuts, ?_, ?_, ?_⟩
  · intro σ a x d contract tracks h t supply k sum valid tk miss
    obtain ⟨path, returned, page, run⟩ :=
      misses σ a x d contract tracks h t supply k sum valid tk miss
    obtain ⟨_, _, depth, rfl⟩ := missDepth (supply.input c cmp) d (a.read x) c h t.root k
      (· = path) ((returned _).mpr rfl)
    exact ⟨_, returned, depth, page, run, TableApi.remove _ _ _ _ _⟩
  · exact fun s k tk => ⟨empty s k tk, TableApi.remove _ _ _ _ _⟩
  · intro σ a x d contract tracks q buf k v base size tk tv fits room
    exact ⟨first σ a x d contract tracks q buf k v base size room, applied tk tv fits _ _⟩

theorem edits (runs : Native) : Edits :=
  ⟨fun c => calls (runs.1 c), fun c => calls (runs.2 c)⟩

end TableProgress
