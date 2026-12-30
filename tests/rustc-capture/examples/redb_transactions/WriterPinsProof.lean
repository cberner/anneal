-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterPins
import ReaderCountsProof
import PinProof

namespace MVCC.WriterPins
open Reclaim MirEvidencePublishMir ReturnCode

theorem linked (pin : Pin) (more : Bool) :
    MirView.trace body_register (choices more pin) = pin.log more := by
  rw [Links.law.allPublishMir.link_register.events]
  cases pin <;> rfl

theorem emptied (base n k : Nat) (keys : List Nat) :
    remove base k (n + k + keys.length) ((rows base keys).map Prod.snd) =
      some (n + k) := by
  induction keys with
  | nil => rfl
  | cons id keys ih =>
    change remove base k (n + k + keys.length + 1)
      (base :: (rows base keys).map Prod.snd) = _
    have eq := Nat.add_right_comm n k keys.length
    rw [remove, ite_eq_left rfl, eq, ReaderCounts.removed, ← eq, Option.bind_some]
    exact ih

theorem cleared (base n k : Nat) (keys work : List Nat) :
    clear base k (initial base keys work n k) = some ⟨[], work, n + k⟩ := by
  unfold clear initial
  rw [CommitCode.tracking.2.2.2, Option.bind_some, emptied]
  rfl

theorem recorded (base id n k : Nat) (keys work : List Nat) (more : Bool) :
    register base id k (initial base keys work n k) more .done =
      some (initial base (id :: keys) (if more then id :: work else work) n k,
        false) := by
  let old := initial base keys work n k
  have op : register base id k old more .done =
      (ReaderCounts.add k old.refs).map (fun r =>
        (Physical.mk ((id, base) :: old.entries)
          (if more then id :: work else work) r, false)) := by
    cases more <;> rfl
  have added : ReaderCounts.add k old.refs = some (old.refs + 1) := by
    dsimp only [old, initial]
    rw [Nat.add_right_comm n k keys.length]
    exact ReaderCounts.up _ _
  rw [op, added]
  rfl

theorem unchanged (base id k : Nat) (old : Physical) (more : Bool) :
    register base id k old more .add = some (old, true) := by
  change (ReaderCounts.compensate old.refs).map
    (fun n => ({ old with refs := n }, true)) = _
  rw [(ReaderCounts.both _).1]
  rfl

theorem law : Law := by
  refine ⟨linked, ?_⟩
  intro base now id keys work n k prev le lt
  refine ⟨prev.fresh lt, prev.insert le lt, cleared _ _ _ _ _, ?_⟩
  intro more pin
  cases pin with
  | lock => rfl
  | add => exact unchanged _ _ _ _ _
  | done => exact recorded _ _ _ _ _ _ _

end MVCC.WriterPins
