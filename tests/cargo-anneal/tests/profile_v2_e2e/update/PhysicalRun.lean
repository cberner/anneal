-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalBytes

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

variable {db : Direct.Backend τ} {c : Config} {h : History τ}
   {q : Schedule} {i j n : Nat} {rs more : List Request}

-- Reuse the page-run rule on just the published prefix. The
-- following suffix can contain more writes to these very pages.
private theorem single (valid : h.Valid db)
    (ok : Matches db c h 0 n rs)
    {tail : List Request} (prefixEq : q.requests = rs ++ tail) (le : i ≤ j) (limit : j ≤ n) :
    Direct.Run db c (h.state i) (batch q i j) (h.state j) := by
  let first : History τ := ⟨h.state, h.writes.take n⟩
  let only := { q with subtree := rs, root := [] }
  have actual : first.Valid db := by
    intro k p out eq
    change (h.writes.take n)[k]? = some (p, out) at eq
    rw [List.getElem?_take] at eq
    split at eq
    · exact valid k p out eq
    · cases eq
  have same : only.requests = rs := List.append_nil _
  have seen : first.accepts db c only = true := by
    unfold History.accepts
    rw [same]
    have get := ok.2.2
    rw [List.drop_zero, Nat.sub_zero] at get
    exact get
  have enough : j ≤ rs.length := by
    have length := ok.size
    rw [Nat.zero_add] at length
    exact length ▸ limit
  have one := batchRun actual seen le (by rw [same]; exact enough)
  have agrees : batch only i j = batch q i j := by
    unfold batch pending
    rw [same, List.take_drop, List.take_drop, Nat.add_sub_of_le le]
    have head := congrArg (List.take j) (List.take_left (l₁ := rs)
      (l₂ := tail))
    rw [List.take_take, Nat.min_eq_left enough] at head
    rw [prefixEq]
    exact congrArg (List.drop i) head.symm
  rw [agrees] at one
  exact one

theorem transitions {z y : σ} {a : Adapter σ τ} {pos : σ → Nat} {e : Engine σ}
    {path : List (σ × σ)} {d : Nat} (span : Segment e a.service d z y path)
    (moves : path.all (ordered pos) = true) (limit : pos y ≤ n)
    (valid : h.Valid db) (ok : Matches db c h 0 n rs)
    {tail : List Request} (prefixEq : q.requests = rs ++ tail) :
    pos z ≤ n ∧ Pays (report a q h pos) db c path := by
  induction span with
  | @stop x y _ _ =>
    have up : pos x ≤ pos y := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp moves).1
    refine ⟨Nat.le_trans up limit, ?_⟩
    intro t elem
    cases List.mem_singleton.mp elem
    exact single valid ok prefixEq up limit
  | @more x w y path _ _ _ ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true _ _ |>.mp moves
    have up : pos x ≤ pos w := of_decide_eq_true step
    obtain ⟨bound, paid⟩ := ih rest limit
    refine ⟨Nat.le_trans up bound, ?_⟩
    intro t elem
    cases elem with
    | head => exact single valid ok prefixEq up bound
    | tail _ ht => exact paid t ht

end Update.Descent.Physical
