-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateSpec
import Tree

namespace Update
open Spec

theorem singleton (v : View) : rows (some v) = v.rows :=
  List.append_nil _

-- A build certificate describes how the bytes in the final store
-- assemble the row sequence. The physical write history comes from
-- TreeEdit.Commit. A retained group can include an oversized leaf
-- in its own allocation. Plan.delete on an empty left group records
-- that undivided right group, without imposing a new split test.
private theorem intact {c : Config} {xs : List Entry}
    (live : xs ≠ []) (fits : xs.length < 65536) : Plan c xs [xs] := by
  have witness := Plan.delete (c := c) true [] xs (by decide) (Nat.le_of_lt_succ fits)
  cases xs with
  | nil => exact False.elim (live rfl)
  | cons => exact witness

theorem vacant (c : Config) (s db : Store) : Rebuild c s db 0 [] [] :=
  .leaves (.write [] (by decide)) (fun v hv => by cases hv)

private theorem group {c : Config} {s db : Store} {h : Nat}
    (each : ∀ v, WellFormedTree c db h v → Rebuild c s db h v.rows [v])
    {vs : List View} (live : vs ≠ []) (kids : subtrees c db h vs) :
    Rebuild c s db h (contents vs) vs := by
  induction vs with
  | nil => exact False.elim (live rfl)
  | cons v vs ih =>
    have first := each v (kids v (.head _))
    cases vs with
    | nil =>
      change Rebuild c s db h (rows (some v)) [v]
      rw [singleton]
      exact first
    | cons w ws =>
      have more := ih (List.cons_ne_nil _ _) (fun u hu => kids u (.tail _ hu))
      exact .join first more

-- Reconstruct each child run before applying promote. The endpoint
-- checks follow from the partition and the nonempty child invariant.
theorem rebuild {c : Config} (order : Spec.Transitive c)
    (s : Store) {db : Store} {h : Nat} {v : View}
    (tree : WellFormedTree c db h v) : Rebuild c s db h v.rows [v] := by
  induction h generalizing v with
  | zero =>
    let ⟨shape, live, small, _, placed⟩ := tree
    refine .leaves (intact live small) ?_
    intro w hw
    cases List.eq_of_mem_singleton hw
    exact ⟨shape, placed⟩
  | succ h ih =>
    let ⟨vs, ks, raw, bytes, part, values, under, apart, kids⟩ := tree
    have alive : vs ≠ [] := by
      intro empty
      rw [empty] at part
      cases part
    have children := group (s := s) (fun _ tree => ih tree) alive kids
    have bounds := (Tree.endpoint_law c order db h vs ks kids).mpr part
    have same : assemble v.root vs = v := by
      unfold assemble
      rw [← under, ← values]
    have fresh : written c db v.root vs ks := by
      refine ⟨⟨raw, bytes⟩, ?_⟩
      rw [same]
      exact apart
    have done := Rebuild.promote children bounds fresh
    rw [same, ← values] at done
    exact done

end Update
