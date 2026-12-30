-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PendingLoop
import CutoffProof

namespace MVCC.PendingScan
open TypedCalls MirEvidenceHorizonMir Reclaim

theorem available (ks xs : List Nat) :
    ∃ t, Bound ks xs t ∧ t.events = beginScan ++ turns ks xs := by
  obtain ⟨t, steps, log⟩ := loop ks xs (enter (path ks xs))
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((TypedSteps.count _ _ 6).trans steps), log⟩

theorem reduce (ks xs : List Nat) :
    MirView.fold (reply ks) (.pending xs) ((turns ks xs).filter relevant) =
      some (.done (first ks xs)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [turns, first, List.filter_cons]
    cases yes : ks.contains i with
    | true =>
      change MirView.fold (reply ks) (.checked i xs (ks.contains i))
        [.branch (.result 11) 1] = _
      rw [yes]
      rfl
    | false =>
      rw [ite_eq_right (by decide), List.filter_append]
      change MirView.fold (reply ks) (.checked i xs (ks.contains i))
        (.branch (.result 11) 0 :: (turns ks xs).filter relevant) = _
      rw [yes]
      exact ih

theorem seen {ks xs t} (ok : Bound ks xs t) : Seen ks xs t := by
  obtain ⟨u, ran, log⟩ := available ks xs
  cases (TypedSteps.law body_oldPending).2 _ |>.2 _ _ ok ran
  have folded : MirView.fold (reply ks) (.pending xs) (t.events.filter relevant) =
      some (.done (first ks xs)) := by
    rw [log, List.filter_append]
    exact reduce ks xs
  exact ⟨log, folded, effect (fun _ => rfl) folded, Cutoff.iterate _ _⟩

theorem law : Law := by
  constructor
  · intro ks xs
    obtain ⟨t, bound, _⟩ := available ks xs
    exact ⟨⟨t, bound⟩, fun _ => seen⟩
  · intro w tx
    rw [← (Cutoff.law.2.2.2.2 w).1, Cutoff.query, Cutoff.iterate]
    exact ⟨rfl, rfl⟩

end MVCC.PendingScan
