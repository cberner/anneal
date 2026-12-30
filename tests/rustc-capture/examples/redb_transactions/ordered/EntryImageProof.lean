-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryImageClient
import DeviceImageProof
import DecrementRunProof

namespace MVCC.EntryImage
open DecrementRun DeviceImage TypedCalls MirEvidenceTxReadMir

theorem available (n) : ∃ i : Invocation Memory, Started i (some (n + 1)) := by
  have passed := DecrementRun.Client.runCount n
  cases h : execute n with
  | none => rw [h] at passed; cases passed
  | some pair =>
    obtain ⟨vs, s⟩ := pair
    exact ⟨⟨input n vs s, tracked State⟩,
      DeviceImage.law.2 _ _ device departing ReadCode.effect _ _ _ _ _ h⟩

theorem bound {M} {i : Invocation M} {n t} (started : Started i (some (n + 1)))
    (used : Uses body_decrement (ReaderFrames.releasePath n) t) : Bound i n t := by
  have actual := image started
  have seen := (observed used).1
  obtain ⟨vs, s, saved⟩ := seen
  obtain ⟨same, last⟩ := saved.only _ _ actual.projected
  have ds := (congrArg ControllerPath.decisions same).trans saved.choices
  have link := Links.law.allTxReadMir.link_decrement
  have checked := (TypedPath.law _ _ _ link _ _ started.admitted).2.1 t (ds.symm ▸ used)
  exact ⟨checked, ⟨_, _, saved⟩, actual,
    (congrArg State.saved last).trans saved.saved, (congrArg State.entry last).trans saved.entry,
    (congrArg State.removed last).trans saved.removed⟩

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro M i x started
  have pos : x = none ∨ x = some 0 → False := fun bad =>
    DecrementRun.law.2 x bad ⟨_, _, (image started).projected⟩
  match x with
  | none => exact False.elim (pos (.inl rfl))
  | some 0 => exact False.elim (pos (.inr rfl))
  | some (n + 1) =>
    obtain ⟨_, used⟩ := (DecrementRun.law.1 n).1
    exact ⟨n, rfl, ⟨_, bound started used⟩, fun _ => bound started⟩

end MVCC.EntryImage
