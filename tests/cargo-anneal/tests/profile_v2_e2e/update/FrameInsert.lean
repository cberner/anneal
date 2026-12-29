-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameEnter
import FrameBatch

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog Direct
open Rebuild (Grant)

variable {byte : Bool} {t : Tip} {prior : Data} {s : Store}
  {r u : Result} {rs : List Request}

def received (g : Data) (r : Result) : Result :=
  { r with old := r.old.map (fun _ => g) }

private theorem saved (t : Tip) (g : Data) (p : Page) (extra : Option (Bytes × Child)) :
    received g (Rebuild.result t.x p extra) = AtLeaf.withPrior g t.x p extra := by
  unfold received Rebuild.result AtLeaf.withPrior LeafCall.Slot.prev
  cases t.x.found <;> rfl

private theorem fast {image} (path : AtLeaf.Fast prior byte t.a t.x t.kv image) :
    (inPlace byte prior t image).serves (Direct.Path.insert byte)
      (success (AtLeaf.withPrior prior t.x t.a.p none).arg) := by
  unfold AtLeaf.Fast at path
  unfold Start.serves inPlace
  dsimp only at path ⊢
  cases yes : t.x.found with
  | false =>
    rw [yes] at path
    exact run path
  | true =>
    rw [yes] at path
    exact forward path fun _ _ own =>
      primitive .bytes own fun _ _ rest => run rest

theorem edited (home : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (last : t.x.i = LeafCall.n t.a → t.r = [])
    (path : AtLeaf.EditsWith prior byte t s r rs) :
    ∃ state, Leaf byte prior t s rs state ∧
      (state.serves (Direct.Path.insert byte) (success (received prior r).arg) →
        LeafEntry byte t state) ∧ state.serves (Direct.Path.insert byte)
      (success (received prior r).arg) := by
  cases path with
  | fast ordinary permit image write ran =>
    rw [saved]
    exact ⟨_, .edit image write,
      ordinaryEntry home ordinary permit (.inl rfl) rfl, fast ran⟩
  | copy hit permit g ran =>
    refine ⟨_, .copy g hit,
      ordinaryEntry home (fun no => by rw [hit] at no; contradiction)
        permit (.inr rfl) rfl, ?_⟩
    rw [saved]
    have found : t.x.found = true := hit
    unfold AtLeaf.withPrior
    rw [found]
    exact forward ran fun _ _ owned =>
      primitive .tracker owned fun _ _ patch => forward patch fun _ _ queued =>
        primitive .retire queued fun _ _ rest => run rest
  | large miss early g k kv only ran =>
    exact ⟨_, .large g k kv only miss, earlyEntry home miss early rfl rfl,
      primitive .tracker ran fun _ _ rest => run rest⟩
  | append miss ordinary permit next path g k kv last ran =>
    exact ⟨_, .append g k kv last miss,
      buildEntry home ordinary permit next path (.inl rfl) rfl,
      forward ran fun _ _ own => primitive .tracker own fun _ _ rest => run rest⟩
  | single ordinary filled g build ran =>
    rw [saved]
    exact ⟨_, .single g last,
      buildEntry home ordinary filled.1 filled.2.1 filled.2.2.1 (.inr rfl) rfl,
      wholeRun (g := g) filled build ran⟩
  | both ordinary filled g h k build ran =>
    rw [saved]
    exact ⟨_, .both g h k last,
      buildEntry home ordinary filled.1 filled.2.1 filled.2.2.1 (.inr rfl) rfl,
      splitRun (g := g) (h := h) filled build ran⟩

theorem joined {l} (path : Rise.Joined byte l r u rs) :
    ∃ state, Parent byte l r rs state ∧ state.serves (Direct.Path.insert byte)
      (success u.arg) := by
  cases path with
  | keep empty change ran => exact ⟨_, .same empty change, forward ran fun _ _ rest => release rest⟩
  | patch empty change ran => exact ⟨_, .patch empty change, forward ran fun _ _ rest => release rest⟩
  | clone empty change g ran =>
    exact ⟨_, .clone g empty change, forward ran fun _ _ own => primitive .tracker own fun _ _ copy =>
      forward copy fun _ _ rest => release rest⟩
  | rebuild k y extra _ packed ran =>
    cases ran with
    | single g path =>
      exact ⟨_, .single k y g extra packed,
        prepareBranch packed (forward path fun _ _ rest => release rest)⟩
    | split g h path =>
      exact ⟨_, .both k y g h extra packed,
        prepareBranch packed (forward path fun _ _ own => primitive .bytes own
          fun _ _ copy => forward copy fun _ _ rest => release rest)⟩

end Update.Frame
