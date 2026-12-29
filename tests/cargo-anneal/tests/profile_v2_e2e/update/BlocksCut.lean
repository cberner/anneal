-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksRuleSpec

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

variable {b : Bool} {c : Config} {k : Bytes} {g : Data}
    {ys : List Data} {bills : List (List Request)}

private theorem keep {rs ys bills y body init} (h : Prepared rs ys bills)
    (run : Frame.Executes ⟨body, init (ys.head?.getD unit)⟩ y) :
    Prepared (passive body init :: rs) (y :: ys) ([] :: bills) :=
  .cons (charge := fun _ => some []) h ⟨rfl, rfl⟩ run rfl

theorem missing {t : Driver.Search}
    (path : Frame.forwarded b false c k absent t ys) :
    Prepared (miss b c k t) ys (List.replicate ys.length []) := by
  induction t generalizing ys with
  | stop =>
    match ys with
    | [] | [_] => cases path
    | x :: y :: tail =>
      obtain ⟨noMore, low, high⟩ := path
      change tail = [] at noMore
      subst tail
      exact keep (keep .nil low) high
  | frame _ _ _ _ _ _ _ ih =>
    match ys with
    | [] | [_] => cases path
    | x :: y :: tail =>
      obtain ⟨rest, low, high⟩ := path
      rw [List.length_cons, List.replicate_succ,
        List.length_cons, List.replicate_succ]
      exact keep (keep (ih rest) low) high

-- There are three returns at a successful leaf and two per
-- ancestor. Only the slot and the branch repair can post changes.
theorem removed {route}
    (paid : Charges.Erase b c k g route ys bills) :
    Prepared (erase b c k g route) ys bills := by
  induction paid with
  | @tip j vs bill h debit =>
    match vs with
    | [] | [_] => cases h
    | x :: y :: rest =>
      obtain ⟨atSlot, low, high⟩ := h
      match rest with
      | [v] =>
        have slotRun : Prepared [slot b c g j] [v] [bill] :=
          .cons (charge := Publish.cutAt j) .nil ⟨rfl, rfl⟩ atSlot debit
        exact keep (keep slotRun low) high
      | [] | _ :: _ :: _ => cases atSlot
  | @branch w op child x y ys bill bills answer _ charge repair forward ih =>
    refine keep ?_ forward
    exact .cons (charge := fun _ => some bill) ih
      ⟨answer, bill, charge, rfl, rfl⟩ repair rfl

end Update.Descent.Blocks
