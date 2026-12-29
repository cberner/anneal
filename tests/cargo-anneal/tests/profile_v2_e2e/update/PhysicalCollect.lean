-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalIntervals
import BlocksFront
import ChargesOrder

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

variable {db : Direct.Backend τ} {c : Config} {h : History τ}
   {q : Schedule} {i j n : Nat} {rs more : List Request}

-- The primitive inputs guarantee a local computation at each
-- frame. Work from the leaf back up to the original call, using
-- the observed child reply to discharge the next frame.
theorem collect {rules ys bills samples times}
    (plan : Blocks.Prepared rules ys bills)
    (localRead : Reads db c h rules samples times)
    (connected : Joined 0 n times) :
    samples.map Sample.slot = ys.map some ∧ read samples = ys.head? ∧
    Matches db c h 0 n (Charges.total bills) ∧
    ∀ (q : Schedule) tail, q.requests = Charges.total bills ++ tail →
      times.map (fun t => batch q t.1 t.2) = bills := by
  induction plan generalizing n samples times with
  | nil =>
    match samples, times with
    | [], [] =>
      cases connected
      exact ⟨rfl, rfl, ⟨Nat.le_refl _, Nat.zero_le _, rfl⟩, fun _ _ _ => rfl⟩
    | [], _ :: _ => cases localRead
    | _ :: _, _ => cases localRead
  | @cons rule rs ys bills p charge v bill _ lift ran paid ih =>
    match samples, times with
    | [], _ => cases localRead
    | _ :: _, [] => cases localRead
    | x :: xs, (i, j) :: rest =>
      obtain ⟨before, current⟩ := localRead
      cases connected with
      | cons child =>
        obtain ⟨replies, head, checked, earlier⟩ := ih before child
        rw [head] at current
        obtain ⟨align, ops, seen, debit⟩ := current p charge lift
        have slot := (align.exactPath align ran).2.2
        rw [slot] at seen
        have eq := Option.some.inj (seen.symm.trans paid)
        cases eq
        rw [List.map_cons, List.map_cons, slot, replies, Charges.later]
        refine ⟨rfl, slot, checked.join debit, ?_⟩
        intro q tail all
        rw [List.map_cons, checked.slice debit all]
        rw [List.append_assoc] at all
        rw [earlier q _ all]

end Update.Descent.Physical
