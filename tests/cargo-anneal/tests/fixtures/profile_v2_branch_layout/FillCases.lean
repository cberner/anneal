-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBuilderSpec

namespace FillBounds.Sample
open Spec TreeFlow BuilderBudget PageLog

-- Small order-zero pages make the boundary cases cheap to replay.
-- For u64 keys and values, four entries take 68 bytes. With 60-byte
-- pages the 20-byte final leaf is exactly at the threshold. With 64
-- bytes it is short by one byte, so the two leaves split evenly.
def fixed (n : Nat) := wordKeys ⟨n, some 8, some 8, fun _ _ => False⟩
def item (n : Nat) : Entry := (little 8 n, little 8 0)
def four := [item 1, item 2, item 3, item 4]

theorem fixed_tail :
    Packing.batches (fixed 60) four = [[item 1, item 2, item 3], [item 4]] ∧
    Packing.batches (fixed 64) four = [[item 1, item 2], [item 3, item 4]] ∧
    disposition (fixed 60) 1 16 = .rebuild ∧
    disposition (fixed 64) 1 16 = .merge := ⟨rfl, rfl, rfl, rfl⟩

private theorem fixed_inputs (n : Nat) : Packing.Inputs (fixed n) four := by
  have lengths : ∀ x, x ∈ four → x.1.length = 8 ∧ x.2.length = 8 := by
    intro x h
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e <;> subst x <;> exact ⟨rfl, rfl⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro x h
    rw [(lengths _ h).1, (lengths _ h).2]
    decide
  · change four.Pairwise (fun x y => rank x.1 < rank y.1)
    decide
  · intro x h w ew
    change some 8 = some w at ew
    cases ew
    let ⟨p, mem, eq⟩ := List.mem_map.mp h
    subst x
    exact (lengths _ mem).1
  · intro x h w ew
    change some 8 = some w at ew
    cases ew
    let ⟨p, mem, eq⟩ := List.mem_map.mp h
    subst x
    exact (lengths _ mem).2

-- The middle item exactly fits a page alone. A normal two-way split
-- keeps it with its predecessor, making an oversized multi-entry page
-- and a sparse right page. Greedy packing emits three separate pages.
noncomputable def bytes := byteKeys ⟨64, none, none, fun _ _ => False⟩
def short (n : Nat) : Entry := ([BitVec.ofNat 8 n], [])
def big : Entry := ([2], List.replicate 51 0)
def uneven := [short 1, big, short 3]

theorem skew :
    leafSize bytes [big] = 64 ∧ absorbs bytes [short 1] [big] = false ∧
    Spec.pack bytes uneven = [[short 1, big], [short 3]] ∧
    leafSize bytes [short 1, big] = 73 ∧ leafSize bytes [short 3] = 13 ∧
    Packing.batches bytes uneven = [[short 1], [big], [short 3]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem byte_inputs : Packing.Inputs bytes uneven := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro x h
    cases h with
    | head => decide
    | tail _ h =>
      cases h with
      | head => decide
      | tail _ h => cases List.eq_of_mem_singleton h; decide
  · change uneven.Pairwise (fun x y => compareBytes x.1 y.1 = .less)
    refine .cons ?_ (.cons ?_ (.cons (fun _ h => by cases h) .nil))
    · intro x h
      cases h with
      | head => rfl
      | tail _ h => cases List.eq_of_mem_singleton h; rfl
    · intro x h
      cases List.eq_of_mem_singleton h
      rfl
  · intro _ _ _ eq; cases eq
  · intro _ _ _ eq; cases eq

theorem instance_calls (checks : LeafBatches) :
    Packing.LeafPlan (fixed 60) four ∧ Packing.LeafPlan (fixed 64) four ∧
      Packing.LeafPlan bytes uneven ∧ LeafDivision.Calls (fixed 64) four :=
  ⟨(checks _ _ (fixed_inputs 60)).1, (checks _ _ (fixed_inputs 64)).1,
    (checks _ _ byte_inputs).1,
    (checks _ _ (fixed_inputs 64)).2.2.2.1 [] [item 1, item 2, item 3] [item 4]
      rfl (by decide)⟩

def child (n : Nat) : Splice.Arm := ⟨⟨0,n,0⟩, 0, some [BitVec.ofNat 8 n]⟩
def three := [child 0, child 1, child 2]

theorem fanout :
    Splice.branches bytes [] three = [[child 0, child 1], [child 2]] ∧
    Level.batches bytes three = [three] ∧ used bytes three = 90 ∧
    ¬splitBranch bytes 2 2 := ⟨rfl, rfl, rfl, fun h => Nat.not_succ_le_self _ h.1⟩

end FillBounds.Sample
