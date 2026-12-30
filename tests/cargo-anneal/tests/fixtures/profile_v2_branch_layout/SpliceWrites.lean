-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceForest
import SpliceAlive

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

-- Work backwards from the final directory. Every page that is live
-- and outside the pending retirements survives the remaining writes.
-- Keep the untouched evidence for the byte-level frame condition too.
def Keeps (d e : Directory) (rs : List Request) (gone : List Page) :=
  ∀ p n, d p = some n → p ∉ gone → Untouched rs p ∧ e p = some n

def Visible (e : Directory) (rs : List Request) :=
  ∀ r, r ∈ rs → e r.target = expected r.op

def Allocates : Directory → List Request → Prop
  | _, [] => True
  | d, r :: rs => Fresh d r.target ∧ (∃ n, expected r.op = some n) ∧
      Allocates (PageLog.advance d r) rs

variable {d e : Directory} {rs ts : List Request} {gone : List Page}
  {c : Config} {gs : Packing.Supply} {i : Nat} {xs : List Arm}

theorem Visible.split (a : Visible e (rs ++ ts)) :
    Visible e rs ∧ Visible e ts :=
  ⟨fun _ m => a _ (List.mem_append_left _ m),
   fun _ m => a _ (List.mem_append_right _ m)⟩

theorem Allocates.append (a : Allocates d rs) (b : Allocates (final d rs) ts) :
    Allocates d (rs ++ ts) := by
  induction rs generalizing d with
  | nil => exact b
  | cons r rs ih => exact ⟨a.1, a.2.1, ih a.2.2 b⟩

theorem Allocates.publish (a : Allocates d rs) (held : Held d gone)
    (later : Keeps (final d rs) e ts gone) :
    Keeps d e (rs ++ ts) gone ∧ Visible e rs := by
  induction rs generalizing d with
  | nil => exact ⟨later, fun _ m => nomatch m⟩
  | cons r rs ih =>
    let ⟨fresh, ⟨n, made⟩, rest⟩ := a
    have retained : Held (PageLog.advance d r) gone := by
      intro p m
      obtain ⟨node, found⟩ := held p m
      exact ⟨node, (away _ _ (different fresh found)).trans found⟩
    let ⟨keep, written⟩ := ih rest retained later
    constructor
    · intro p node found off
      have ne := different fresh found
      let ⟨same, live⟩ := keep p node ((away _ _ ne).trans found) off
      refine ⟨?_, live⟩
      intro t m
      cases m with
      | head => exact ne
      | tail _ m => exact same _ m
    · intro t m
      cases m with
      | head =>
        have loc : PageLog.advance d r r.target = some n :=
          (here _ _ _).trans made
        exact (keep _ _ loc (avoid fresh held)).2.trans made.symm
      | tail _ m => exact written _ m

theorem leavesFresh {groups : List (List Entry)}
    (grant : Packing.Grants c gs d i groups) :
    Allocates d (Packing.writes gs i groups) := by
  induction groups generalizing d i with
  | nil => trivial
  | cons _ _ ih => exact ⟨grant.1.1.1, ⟨_, rfl⟩, ih grant.2⟩

theorem branchesFresh {groups : List (List Arm)}
    (grant : Level.Grants c gs d i groups) :
    Allocates d (Level.writes gs i groups) := by
  induction groups generalizing d i with
  | nil => trivial
  | cons _ _ ih => exact ⟨grant.1.1, ⟨_, rfl⟩, ih grant.2.2⟩

theorem crownFresh {place : Supplies} {n : Nat}
    (space : Space c place n xs d) :
    Allocates d (climb c place n xs).writes := by
  induction n generalizing xs d with
  | zero => trivial
  | succ n ih =>
    rw [climb]
    by_cases more : 1 < xs.length
    · rw [ite_eq_left more]
      exact (branchesFresh (space more).1).append (ih (space more).2)
    · rw [ite_eq_right more]
      trivial

theorem releases (d : Directory) (ps : List Page) :
    Keeps d (final d (ps.map retire)) (ps.map retire) ps := by
  intro p node found off
  exact ⟨notReleased off, (preserved (notReleased off)).trans found⟩

end TreeEdit.Flush
