-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafMore
import TailLayout
import TreeEffect

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs tail : List Entry}
  {front groups : List (List Entry)} {i k : Nat} {ds rs : List Data}
  {sep : Separator} {gs : Supply}

theorem iterate (span : rs.drop k = ranges i groups)
    (count : ds.length = k) (room : k + (groups ++ divided tail).length < 2 ^ 63)
    (sized : Sized (groups ++ divided tail)) :
    buildLoop c all rs (balancedRange (i + groups.flatten.length) tail) ds k
      (success (.vector (ds ++ (stamps sep gs k (groups ++ divided tail)).map stamped)))
      (makeLeaves c all tail gs sep k i groups) := by
  induction groups generalizing ds k i with
  | nil =>
    rw [← count] at room
    exact finishLoop (List.drop_eq_nil_iff.mp span) room sized
  | cons xs groups ih =>
    rw [ranges] at span
    have pos := current span
    have live := (sized xs (.head _)).1
    have low := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr live) (Nat.le_add_left xs.length i)
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at room
    have ahead := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
    have safe := Nat.lt_trans ahead (by decide : 2 ^ 63 < 2 ^ 64)
    have fit : ds.length < 2 ^ 63 := count.symm ▸ Nat.lt_trans (Nat.lt_succ_self k) ahead
    have smaller : Sized (groups ++ divided tail) := fun l mem => sized l (.tail _ mem)
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc,
      makeLeaves, List.append_assoc, List.cons_append, stamps, List.map_cons,
      List.flatten_append, flatTail]
    refine place pos.1 pos.2.1 low safe
      (nextTag pos.2.2 safe fit (restSized smaller) ?_)
    let key := bound sep (lastOf xs) (groups.flatten ++ tail)
    have size : (ds ++ [stamped ((gs k).p, key)]).length = k + 1 := by
      rw [List.length_append, count]
      rfl
    have h := ih pos.2.2 size room smaller
    rw [List.append_assoc] at h
    exact h

theorem create (small : all.length < 2 ^ 63) (flat : front.flatten ++ tail = all)
    (sizes : Sized (front ++ divided tail)) :
    plannedLeaves c all front tail (reply (stamps sep gs 0 (front ++ divided tail)))
      (makeLeaves c all tail gs sep 0 0 front) := by
  have room := countLimit _ (fun x m => (sizes x m).1)
  rw [List.flatten_append, flatTail, flat] at room
  have ok : 0 + (front ++ divided tail).length < 2 ^ 63 := by
    rw [Nat.zero_add]
    exact Nat.lt_of_le_of_lt room small
  apply startLoop
  have h := iterate (c := c) (sep := sep) (gs := gs) (i := 0) (k := 0)
    (rs := ranges 0 front) (ds := []) (all := all) rfl rfl ok sizes
  rw [Nat.zero_add] at h
  exact h

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {xs tail : List Entry} {front groups : List (List Entry)}
  {k : Nat} {sep : Separator} {gs : Supply}

theorem reserve {d : Directory} (grants : Grants c gs d k groups)
    (allowed : ∀ xs, xs ∈ groups → LeafGrant c xs) :
    Prepared c d (writes gs k groups) := by
  induction groups generalizing k d with
  | nil => trivial
  | cons xs groups ih =>
    let ⟨⟨⟨fresh, buffer⟩, ends⟩, more⟩ := grants
    exact ⟨allowed xs (.head _) _ _ _ fresh buffer ends,
      ih more (fun _ mem => allowed _ (.tail _ mem))⟩

theorem replacement (pages : PageLog.Law) (leaf : PageLog.LeafPlan)
    (sizes : Splice.LeafLaw) : ReplacementLaw := by
  intro c xs inputs plan
  let ⟨small, pairs, ordered, keys, values⟩ := inputs
  let ⟨_, flat, valid⟩ := sizes c xs
  refine ⟨flat, valid, ?_⟩
  intro gs sep
  refine ⟨?_, stampedCount gs sep 0 plan, ?_⟩
  · obtain ⟨front, tail, es, events, same, count, layout, start⟩ := decision c xs pairs
    have eq : plan = front ++ divided tail := layout
    have sized : Sized (batches c xs) := valid
    have formed : batches c xs = front ++ divided tail := layout
    refine ⟨front, tail, es, events, same, eq, count, ?_⟩
    rw [formed] at sized ⊢
    exact start _ _ (create small same sized)
  · intro d s support free base grants
    have allowed := leaf c xs plan support.1 pairs ordered keys values (.inr rfl)
    exact verified pages support free base (reserve grants allowed)

end TreeFlow.Packing
