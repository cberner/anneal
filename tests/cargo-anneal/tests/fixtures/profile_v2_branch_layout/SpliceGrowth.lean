-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceStored
import FillCases

namespace TreeEdit.Flush.Sample
open Spec PageLog TreeFlow SpliceRun Splice
open FillBounds.Sample (item)

-- Use a different region per grant. The base page has 16 bytes.
-- A single u64 pair needs 20 bytes, a binary branch needs 64.
def base : Config := ⟨16, some 8, some 8, fun _ _ => False⟩
def words := wordKeys base
def key (n : Nat) := little 8 n
def page (i order : Nat) : Page := ⟨i, 0, order⟩
def grant (i order : Nat) : Rebuild.Grant :=
  ⟨page i order, List.replicate (16 * 2 ^ order) 0⟩

def empty : Directory := fun _ => none
def blank : Store := fun _ => none
def four := [item 1, item 3, item 7, item 9]
def leaves (i : Nat) := grant i 1
def branches (n i : Nat) := grant (if n = 3 then 4 + i else 6 + i) 2
def seed : Batch := ⟨words, four, fun a _ => a, leaves, branches, 4, none⟩
def start : Gap := ⟨[], [], four, [], []⟩

theorem shape :
    seed.plan = [[item 1], [item 3], [item 7], [item 9]] ∧
    seed.made.length = 4 ∧
    (Level.parents words seed.made (branches 3)).length = 2 ∧
    height seed = 2 ∧ seed.crown.nodes = [⟨page 6 2, stale, some (key 9)⟩] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fixed : Supported words := by
  have fits : PageInput.fits (some 8) := by intro _ eq; cases eq; decide
  exact ⟨by decide, fits, fits⟩

theorem sizes {xs : List Entry} (short : xs.length < 2 ^ 63)
    (only : ∀ x, x ∈ xs → ∃ i, x = item i) (asc : ordered words xs) :
    Packing.Inputs words xs ∧ ∀ x, x ∈ xs → Grow.Key words x.1 := by
  refine ⟨⟨short, ?_, asc, ?_, ?_⟩, ?_⟩
  · intro x m
    obtain ⟨i, rfl⟩ := only x m
    change 8 + 8 ≤ BuilderBudget.storedLimit
    decide
  · intro k m n eq
    obtain ⟨x, found, rfl⟩ := List.mem_map.mp m
    obtain ⟨i, rfl⟩ := only x found
    cases eq
    rfl
  · intro v m n eq
    obtain ⟨x, found, rfl⟩ := List.mem_map.mp m
    obtain ⟨i, rfl⟩ := only x found
    cases eq
    rfl
  · intro x m
    obtain ⟨i, rfl⟩ := only x m
    exact ⟨fun _ eq => by cases eq; rfl,
      by change 8 ≤ BuilderBudget.fieldLimit; decide⟩

theorem initial : seed.Inputs empty blank := by
  have only : ∀ x, x ∈ four → ∃ i, x = item i := by
    intro x m
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have asc : ordered words four := by
    change four.Pairwise (fun x y => rank x.1 < rank y.1)
    decide
  let ⟨inputs, keys⟩ := sizes (by decide) only asc
  exact ⟨fixed, (fun _ _ _ _ bad => nomatch bad), (fun _ _ bad => nomatch bad),
    List.cons_ne_nil _ _, by decide, inputs, keys, (fun _ _ ka _ => ka),
    by decide, ⟨[], trivial, rfl⟩, ⟨[], four, [], rfl, rfl⟩,
    (fun _ m => nomatch m), (fun _ m => nomatch m), .nil⟩

theorem cursor : Cursor seed empty blank start :=
  ⟨List.cons_ne_nil _ _, rfl, rfl, (fun _ => rfl), (fun _ _ _ m => nomatch m),
    rfl, rfl, rfl, rfl⟩

def Below (d : Directory) (i : Nat) :=
  ∀ q n, d q = some n → q.region < i

variable {d : Directory} {i : Nat}

theorem Below.fresh (a : Below d i) (order : Nat) :
    Fresh d (page i order) :=
  fun q n loc => .inl (Nat.ne_of_gt (a q n loc))

theorem Below.step (a : Below d i) (r : Request) (same : r.target.region = i) :
    Below (advance d r) (i + 1) := by
  intro q n loc
  unfold advance put at loc
  by_cases eq : q.region = r.target.region
  · rw [eq, same]; exact Nat.lt_succ_self _
  · rw [ite_eq_right (fun m => eq m.1)] at loc
    exact Nat.lt_succ_of_lt (a q n loc)

theorem Below.leaf (a : Below d i) (n : Nat) (small : i < 1048576) :
    (leaves i).Fits words d [item n] ∧
    Below (advance d ((leaves i).make [item n])) (i + 1) := by
  refine ⟨⟨⟨a.fresh 1, ⟨⟨small, (by decide : 1 ≤ 20), ?_⟩, by decide, rfl,
    (by decide : 32 < 2 ^ 63), ?_⟩⟩,
    ?_⟩, a.step _ rfl⟩
  · change 2 ≤ 1048576; decide
  · change 20 ≤ 32; decide
  · exact fun bad => False.elim (Nat.lt_irrefl 1 bad)

theorem Below.pair (a : Below d i) (xs : List Arm) (small : i < 1048576)
    (k : Nat) (eq : keys xs = [key k]) :
    Storage words d (page i 2) (grant i 2).buf
      (BranchBuild.size words.keyWidth (keys xs)) ∧
    Narrow.BranchSuccess words (keys xs) ∧
    Below (advance d (Level.write (grant i 2) xs)) (i + 1) := by
  rw [eq]
  refine ⟨⟨a.fresh 2, ⟨⟨small, (by decide : 2 ≤ 20), ?_⟩, by decide, rfl,
    (by decide : 64 < 2 ^ 63),
    Nat.le_refl _⟩⟩, ?_, a.step _ rfl⟩
  · change 4 ≤ 1048576; decide
  · exact fun bad => False.elim (Nat.lt_irrefl 1 bad)

theorem supply : seed.SupplyFits empty ∧ Below (final empty seed.log) 7 := by
  have none : Below empty 0 := fun _ _ loc => nomatch loc
  let ⟨f0, d1⟩ := none.leaf 1 (by decide)
  let ⟨f1, d2⟩ := d1.leaf 3 (by decide)
  let ⟨f2, d3⟩ := d2.leaf 7 (by decide)
  let ⟨f3, d4⟩ := d3.leaf 9 (by decide)
  let ⟨b4, c4, d5⟩ := d4.pair (seed.made.take 2) (by decide) 1 rfl
  let ⟨b5, c5, d6⟩ := d5.pair (seed.made.drop 2) (by decide) 7 rfl
  let ⟨b6, c6, d7⟩ := d6.pair (Level.parents words seed.made (branches 3))
    (by decide) 3 rfl
  refine ⟨?_, d7⟩
  refine ⟨⟨f0, f1, f2, f3, trivial⟩, trivial,
    fun _ => ⟨⟨b4, c4, b5, c5, trivial⟩,
      fun _ => ⟨⟨b6, c6, trivial⟩, ?_⟩⟩⟩
  exact fun bad => False.elim (Nat.lt_irrefl 1 bad)

def Grew :=
  seed.Installed (page 6 2) ∧
    Commit words empty blank seed.log [] fun db =>
      Stored words (final empty seed.log) db 2 (page 6 2) four

theorem grew (law : Preserve words (fun a _ => a)) : Grew := by
  obtain ⟨_, _, _, _, _, x, eq, installed, committed⟩ :=
    law seed empty blank start rfl rfl initial cursor supply.1
  rw [shape.2.2.2.2] at eq
  cases eq
  exact ⟨installed, committed⟩

end TreeEdit.Flush.Sample
