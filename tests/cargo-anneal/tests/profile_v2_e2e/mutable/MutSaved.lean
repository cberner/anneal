-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBatchSpec
import ScanRoute
import ScanCross

namespace MutCursor
open Spec TreeFlow SpliceRun TreeEdit.Flush

variable {c : Config} {db : Store} {d : PageLog.Directory}

def Matches (c : Config) (d : PageLog.Directory) (db : Store) (z : Frame) :=
  z.p.c = c ∧ z.p.Live d db ∧
    ∀ k j, z.routes k j = true ↔ k = j ∨ c.lt k j

-- Relate the two decoders through the same bytes. A matching page
-- number does not by itself suffice to identify siblings or routing
-- separators.
theorem links {n t vs ks} {z : Frame} (level : Scan.Level c db n t vs ks)
    (same : t.root = z.p.parent) (held : Matches c d db z) :
    vs.map View.root = z.p.a.ps ∧ ks = z.p.a.ks := by
  obtain ⟨cfg, live, _⟩ := held
  obtain ⟨_, _, present, whereAt, _⟩ := live
  rw [cfg] at present
  obtain ⟨valid, raw, branch⟩ := present _ _ whereAt
  have page := level.decode.1
  rw [same] at page
  exact Node.branch.inj (Option.some.inj (page.symm.trans (Decode.branch branch valid)))

-- Walk the scan path top down while building the splice stack in
-- reverse. At the leaf, its index and count determine the local
-- prefix and suffix lengths, so all four row lists must agree.
theorem save_path {n t x l r} (path : Scan.AtGap c db n t x l r)
    {height top stack before after} (up : Saved c db height top n t stack before after)
    {fs : List Frame} (route : x.path = fs.map frame)
    (live : ∀ z, z ∈ fs → Matches c d db z)
    {pre left right post : List Entry}
    (front : before ++ l = pre ++ left) (back : r ++ after = right ++ post)
    (index : x.tip.pos = left.length) (len : x.tip.len = (left ++ right).length) :
    ∃ v, v.root = x.tip.page ∧ v.rows = left ++ right ∧
      Saved c db height top 0 v (fs.reverse ++ stack) pre post := by
  induction path generalizing fs stack before after with
  | @here t l r data rows =>
    cases fs with
    | cons => cases route
    | nil =>
      change l.length = left.length at index
      change t.rows.length = _ at len
      rw [rows, List.length_append, List.length_append, index] at len
      have a := List.append_inj_left' front index
      have b := List.append_inj_right' front index
      have rest := List.append_inj back (Nat.add_left_cancel len)
      rw [← a, ← b, ← rest.1, ← rest.2]
      exact ⟨t, rfl, rows, up⟩
  | @via h t a u b ks y l r level inner ih =>
    cases fs with
    | nil => cases route
    | cons z more =>
      have head := (List.cons.inj route).1
      have eq := Scan.Frame.mk.inj head
      have this := live z (.head _)
      obtain ⟨children, sep⟩ := links level eq.1 this
      have part := level.split
      rw [sep] at part
      have rows : t.rows = contents a ++ u.rows ++ contents b := by
        rw [level.rows]
        simp [contents, List.flatMap_append, List.append_assoc]
      have down := Saved.child z a u b up eq.1 eq.2 children rows level.below part
        level.children this.2.2
      rw [List.reverse_cons, List.append_assoc]
      exact ih down (List.cons.inj route).2 (fun f mem => live f (.tail _ mem))
        ((List.append_assoc _ _ _).trans front)
        ((List.append_assoc _ _ _).symm.trans back) index len

end MutCursor
