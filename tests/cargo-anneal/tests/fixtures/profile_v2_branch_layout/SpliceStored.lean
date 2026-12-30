-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceAscend
import TreeCount

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

variable {b : Batch} {d : Directory} {s : Store} {g : Gap}
  {c : Config} {cmp : Compare} {pick : Spec.Separator}

theorem countRows (gap : Cursor b d s g)
    (old : g.original.length = b.count) :
    g.result.length = b.count + b.add := by
  rw [← old, gap.2.1, Gap.result, Gap.buffer, Gap.original]
  simp only [List.length_append]
  rw [Nat.add_right_comm g.left.length, ← Nat.add_assoc, Nat.add_right_comm]

theorem spine (ord : KeyOrder b.c cmp) (input : b.Inputs d s)
    (gap : Cursor b d s g) (packing : Packed b) (audit : b.Audit)
    (protect : Cascade.Protect d b.log (b.removed ++ visited b.below))
    (written : Published (final d b.log) b.below b.made)
    (leaves : Group b.c (final d b.log) 0 b.made b.entries)
    (bound : Carry b.c (g.left ++ g.right) b.entries (Level.right b.made).k) :
    g.original.length = b.count ∧
    Group b.c (final d b.log) b.below.length b.spine.nodes g.result := by
  have w := Window.start input gap
  let ⟨_, _, eq, _, _, source⟩ := gap
  rw [eq] at leaves bound
  cases src : b.source with
  | none =>
    rw [src] at source
    let ⟨earlier, left, right, later⟩ := source
    have empty : b.below = [] := by rw [Batch.below, src]; rfl
    rw [Gap.original, Batch.count, src, Batch.spine, empty, Gap.result,
      earlier, later, List.nil_append, List.append_nil]
    rw [left, right, List.nil_append, List.append_nil]
    exact ⟨rfl, leaves⟩
  | some o =>
    rw [src] at source
    obtain ⟨t, v, init, _, count, leaf, rows, saved⟩ := source
    have prior := (saved.focus init).2
    rw [rows] at prior
    have frames : b.below = o.frames := by rw [Batch.below, src]; rfl
    have removed : b.removed = [v.root] := by rw [Batch.removed, src, leaf]; rfl
    have inside :
        Inside (b.removed ++ visited b.below) v (visited o.frames) := by
      rw [removed, frames]
      intro p mem
      cases mem with
      | head => exact .inl (.head _)
      | tail _ m => exact .inr m
    let ⟨_, _, small, _, stages, _⟩ := audit
    have opened := input.openPath
    rw [frames] at opened stages written
    rw [← rows] at bound w
    constructor
    · rw [Batch.count, src, Gap.original, ← prior, ← count]
      rfl
    · rw [Batch.spine, frames]
      exact ascend ord init saved opened inside protect packing.2 small
        stages written w leaves bound

-- The same page log supplies both the stores in the captured splice
-- trace and the directory in which the installed root is decoded.
theorem preserve (ord : KeyOrder c cmp) (sep : Separates c pick)
    (pages : PageLog.Law) (level : Level.Law)
    (replace : Packing.ReplacementLaw) (runs : FillBounds.Runs)
    (splice : SpliceRun.Law) : Preserve c pick := by
  intro b d s g config selected input gap fits
  subst c
  subst pick
  obtain ⟨audit, verified, x, nodes, installed, _⟩ := splice b d s input fits
  have packed : Packed b := ⟨runs.2.2.1 _ _, runs.2.2.2 _⟩
  let ⟨protect, first, written, crown⟩ :=
    published pages level replace input fits
  let ⟨leaves, last⟩ := planted (old := g.left ++ g.right) input ord.trans
    sep replace first
  let ⟨count, group⟩ :=
    spine ord input gap packed audit protect written leaves last
  have root : Group b.c (final d b.log) (height b) b.crown.nodes g.result :=
    crowned (place := b.higher) (n := b.spine.nodes.length)
      ord.trans packed.2 group crown
  rw [nodes] at root
  have atRoot := Forest.only (p := x.p) root
  have bound : g.result.length < 2 ^ 56 := by
    let ⟨db, _, present, free, _⟩ := verified.2.2
    have after : RemovePath.Inputs b.c (final d b.log) db :=
      ⟨input.supported, free, present⟩
    let ⟨t, _, rows, tree, _, _, tracked, _⟩ := atRoot.stored ord after
    have init : Starts b.c (final d b.log) db (height b) t :=
      ⟨after, tree, tracked⟩
    rw [← rows]
    exact init.short
  exact ⟨audit, packed, count, countRows gap count, bound, x, nodes, installed,
    commit ⟨input.supported, input.free, input.base⟩ verified protect
      (fun _ after => atRoot.stored ord after)⟩

end TreeEdit.Flush
