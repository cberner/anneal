-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachKeys

namespace Update.Reach
open Spec TreeFlow TreeFlow.Grow TreeFlow.Cascade TreeEdit PageLog BuilderBudget

-- A promoted key was already checked in the lower builder. The
-- unchanged key slots come from the old branch, including on a split.
def Extra (r : Result) := ∀ k y, r.sibling = some (k, y) → Small k

private theorem emitted {b : Lift.Add} (h : Small b.k)
    (i p tail) (rest : Keys (Lift.keys tail)) : Keys (Lift.keys (b.emit i p tail)) := by
  unfold Lift.Add.emit
  split
  · exact cons h rest
  · exact rest

private theorem copied {b : Lift.Add} (h : Small b.k)
    (i ps ks) (valid : Keys ks) : Keys (Lift.keys (b.tail i ps ks)) := by
  induction ps generalizing i ks with
  | nil => intro _ bad; cases bad
  | cons p ps ih =>
    cases ks with
    | nil => intro _ bad; cases bad
    | cons k ks =>
      exact cons (valid _ (.head _)) (emitted h _ _ _
        (ih _ ks fun _ mem => valid _ (.tail _ mem)))

private theorem combined {b : Lift.Add} (h : Small b.k) (old : Keys b.a.ks) :
    Keys b.parts.keys := by
  change Keys (Lift.keys b.plan)
  unfold Lift.Add.plan
  cases b.a.ps with
  | nil => intro _ bad; cases bad
  | cons p ps => exact emitted h _ _ _ (copied h _ _ _ old)

private theorem empty {r : Result} (h : r.sibling = none) : Extra r := by
  intro k y e
  cases h.symm.trans e

private theorem known {r : Result} {k y} (e : r.sibling = some (k, y))
    (h : Small k) : Extra r := by
  intro a b eq
  cases e.symm.trans eq
  exact h

variable {d e : Directory} {s : Store} {rs ts : List Request}
    {r u : Result} {pick : Separator}

private theorem refit {b : Lift.Add} (sub : Includes d e) (old : Keys b.a.ks)
    (new : Small b.k) (fit : Refit b d u ts) :
    Refit b e u ts ∧ Writes ts ∧ Extra u := by
  have all := combined new old
  cases fit with
  | single small g grant =>
    exact ⟨.single small g (sub.branch grant), ⟨oneBranch all, noPage, trivial⟩,
      empty rfl⟩
  | split large g h left right =>
    exact ⟨.split large g h (sub.branch left) ((sub.add _).branch right),
      ⟨oneBranch (first all _), oneBranch (rest all _), noPage, trivial⟩,
      known rfl (selected all _)⟩

private theorem parent {l : Lift.Layer} (sub : Includes d e) (old : Keys l.a.ks)
    (extra : Extra r) (act : Return l r d u ts) :
    Return l r e u ts ∧ Writes ts ∧ Extra u := by
  cases act with
  | same no eq => exact ⟨.same no eq, trivial, empty rfl⟩
  | inplace no ne =>
    exact ⟨.inplace no ne, ⟨oneBranch old, trivial⟩, empty rfl⟩
  | clone no ne g grant =>
    exact ⟨.clone no ne g ⟨sub.storage grant.1, grant.2⟩,
      ⟨oneBranch old, oneBranch old, noPage, trivial⟩, empty rfl⟩
  | rebuild k y yes fit =>
    obtain ⟨new, cost, top⟩ := refit (b := ⟨l, r, k, y⟩) sub old (extra _ _ yes) fit
    exact ⟨.rebuild k y yes new, cost, top⟩

private theorem leaf {t : Tip} (sub : Includes d e) (act : t.Choice d r rs) :
    t.Choice e r rs ∧ Writes rs ∧ Extra r := by
  cases act with
  | fast start ok =>
    refine ⟨.fast start ok, ?_, empty rfl⟩
    unfold Tip.edit
    split <;> exact ⟨oneLeaf, trivial⟩
  | copy hit no same g grant =>
    exact ⟨.copy hit no same g ⟨sub.storage grant.1, grant.2⟩,
      ⟨oneLeaf, noPage, trivial⟩, empty rfl⟩
  | large miss early g grant k key =>
    exact ⟨.large miss early g (sub.storage grant) k key,
      ⟨oneLeaf, trivial⟩, known rfl key.2⟩
  | append miss start no edge g grant k key =>
    exact ⟨.append miss start no edge g (sub.storage grant) k key,
      ⟨oneLeaf, trivial⟩, known rfl key.2⟩
  | single build small g grant =>
    exact ⟨.single build small g (sub.leaf grant), ⟨oneLeaf, noPage, trivial⟩, empty rfl⟩
  | both build split g h left right k key =>
    exact ⟨.both build split g h (sub.leaf left) ((sub.add _).leaf right) k key,
      ⟨oneLeaf, oneLeaf, noPage, trivial⟩, known rfl key.2⟩

theorem issued {a right ids} (edit : Put pick d s a right r rs ids) :
    Put pick (restrict d) s a right r rs ids ∧ Writes rs ∧ Extra r ∧
      Input a.c a.k a.v := by
  induction edit with
  | tip t base choice keys =>
    obtain ⟨act, writes, extra⟩ := leaf (included d) choice
    exact ⟨.tip t { base with whereAt := retainedLeaf base.whereAt } act keys,
      writes, extra, base.input⟩
  | step l opened slot lower outside action ih =>
    obtain ⟨act, writes, extra⟩ :=
      parent ((included d).batch _) opened.keys ih.2.2.1 action
    exact ⟨.step l { opened with whereAt := retained opened.whereAt opened.keys }
      slot ih.1 outside act, ih.2.1.append writes, extra, ih.2.2.2⟩

theorem root {c x} (sub : Includes d e) (extra : Extra r) (act : Root c r d x ts) :
    Root c r e x ts ∧ Writes ts := by
  cases act with
  | keep done => exact ⟨.keep done, trivial⟩
  | grow k y both g grant =>
    exact ⟨.grow k y both g (sub.storage grant),
      oneBranch (single (extra k y both)), trivial⟩

end Update.Reach
