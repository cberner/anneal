-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceGrowth

namespace TreeEdit.Flush.Sample
open Spec PageLog TreeFlow SpliceRun
open FillBounds.Sample (item)

-- With a 64-byte page the last leaf of the greedy plan is one
-- byte below the one-third threshold. The forced split packs two
-- pairs on either side. Use the original size-bound fixture.
def pack (i : Nat) : Rebuild.Grant := ⟨page i 0, List.replicate 64 0⟩
def sparse : Batch :=
  ⟨FillBounds.Sample.fixed 64, FillBounds.Sample.four, fun a _ => a, pack,
    fun _ i => pack (2 + i), 4, none⟩
def positions : Gap := ⟨[], [], FillBounds.Sample.four, [], []⟩

theorem balanced :
    Splice.leaves sparse.c [] sparse.entries =
      [[item 1, item 2, item 3], [item 4]] ∧
    leafSize sparse.c [item 4] < Nat.div sparse.c.pageSize 3 ∧
    sparse.plan = [[item 1, item 2], [item 3, item 4]] ∧
    sparse.crown.nodes = [⟨page 2 0, stale, some (key 4)⟩] :=
  ⟨rfl, by decide, FillBounds.Sample.fixed_tail.2.1, rfl⟩

theorem feasible :
    sparse.Inputs empty blank ∧ Cursor sparse empty blank positions ∧
    sparse.SupplyFits empty := by
  have only : ∀ x, x ∈ FillBounds.Sample.four → ∃ i, x = item i := by
    intro x mem
    simp only [FillBounds.Sample.four, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have asc : ordered words FillBounds.Sample.four := by
    change FillBounds.Sample.four.Pairwise (fun x y => rank x.1 < rank y.1)
    decide
  let ⟨inputs, keys⟩ := sizes (by decide) only asc
  refine ⟨⟨⟨by decide, fixed.2⟩, (fun _ _ _ _ bad => nomatch bad),
    (fun _ _ bad => nomatch bad), List.cons_ne_nil _ _, by decide, inputs, keys,
    (fun _ _ ka _ => ka), by decide, ⟨[], trivial, rfl⟩,
    ⟨[], sparse.entries, [], rfl, rfl⟩, (fun _ m => nomatch m),
    (fun _ m => nomatch m), .nil⟩,
    ⟨List.cons_ne_nil _ _, rfl, rfl, (fun _ => rfl), (fun _ _ _ m => nomatch m),
      rfl, rfl, rfl, rfl⟩, ?_⟩
  have none : Below empty 0 := fun _ _ loc => nomatch loc
  have d1 := none.step ((pack 0).make [item 1, item 2]) rfl
  have d2 := d1.step ((pack 1).make [item 3, item 4]) rfl
  have buffer (n : Nat) (small : n < 1048576) :
      BuilderBudget.Buffer sparse.c (page n 0) (pack n).buf 64 :=
    ⟨⟨small, (by decide : 0 ≤ 20), (by decide : 1 ≤ 1048576)⟩, by decide, rfl,
      (by decide : 64 < 2 ^ 63), Nat.le_refl _⟩
  have fits (n : Nat) (small : n < 1048576) :
      BuilderBudget.Buffer sparse.c (page n 0) (pack n).buf 36 :=
    { buffer n small with room := (by decide : 36 ≤ 64) }
  refine ⟨⟨⟨⟨none.fresh 0, fits 0 (by decide)⟩, ?_⟩,
    ⟨⟨d1.fresh 0, fits 1 (by decide)⟩, ?_⟩, trivial⟩, trivial,
    fun _ => ⟨⟨⟨d2.fresh 0, buffer 2 (by decide)⟩, ?_, trivial⟩,
      fun bad => False.elim (Nat.lt_irrefl 1 bad)⟩⟩
  · exact fun _ big => False.elim (Nat.not_lt_of_le (by decide : 36 ≤ 64) big)
  · exact fun _ big => False.elim (Nat.not_lt_of_le (by decide : 36 ≤ 64) big)
  · exact fun bad => False.elim (Nat.lt_irrefl 1 bad)

def Balanced :=
  Packed sparse ∧ sparse.Installed (page 2 0) ∧
    Commit sparse.c empty blank sparse.log [] fun db =>
      Stored sparse.c (final empty sparse.log) db 1 (page 2 0) sparse.entries

theorem splitTail (law : Preserve sparse.c (fun a _ => a)) : Balanced := by
  obtain ⟨_, packed, _, _, _, x, eq, installed, committed⟩ :=
    law sparse empty blank positions rfl rfl feasible.1 feasible.2.1
      feasible.2.2
  rw [balanced.2.2.2] at eq
  cases eq
  exact ⟨packed, installed, committed⟩

end TreeEdit.Flush.Sample
