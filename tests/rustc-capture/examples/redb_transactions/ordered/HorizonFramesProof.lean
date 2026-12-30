-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonFramesClient
import PendingScanProof
import ReaderFramesProof
import CallRecords

namespace MVCC.HorizonFrames
open Reclaim TypedCalls ReaderFrames MirEvidenceHorizonMir

theorem tracker (w : Window) :
    Checked body_oldest [] (read 2) (.start (referenced w)) (.done (referenced w).head?) :=
  checked Links.law.allHorizonMir.link_oldest rfl

theorem current (w : Window) :
    Checked body_active [0] exclusive (.item (referenced w).head?) (.done (referenced w).head?) :=
  checked Links.law.allHorizonMir.link_active rfl

theorem unprocessed (w : Window) :
    Checked body_oldWork [] (read 9) (.start (work w)) (.done (work w).head?) :=
  checked Links.law.allHorizonMir.link_oldWork rfl

theorem query (w : Window) (phase : Phase) : (∃ s, Query w phase s) ∧
    ∀ s, Query w phase s → Read w phase s := by
  obtain ⟨⟨a, ran⟩, head⟩ := tracker w
  cases phase with
  | durable n =>
    obtain ⟨⟨b, ok⟩, get⟩ := current w
    refine ⟨⟨.durable a b, ran, ok⟩, ?_⟩
    intro s h
    cases s with
    | durable x y => exact ⟨head x h.1, get y h.2⟩
    | _ => cases h
  | deferred n =>
    obtain ⟨⟨p, call⟩, first⟩ := PendingScan.law.1 (PendingScan.table w) (referenced w)
    obtain ⟨⟨t, work⟩, get⟩ := unprocessed w
    refine ⟨⟨.deferred p t t, call, work, work⟩, ?_⟩
    intro s h
    cases s with
    | deferred z x y => exact ⟨first z h.1, get x h.2.1, get y h.2.2⟩
    | _ => cases h
  | after n =>
    refine ⟨⟨.after a, ran⟩, ?_⟩
    intro s h
    cases s with
    | after x => exact head x h
    | _ => cases h

theorem incremented (phase : Phase) : Runs (increment phase) [] := by
  cases phase with
  | durable n => exact records Links.law.allHorizonMir.link_durableNext rfl
  | deferred n => exact records Links.law.allHorizonMir.link_volatileNext rfl
  | after n => exact records Links.law.allHorizonMir.link_afterNext rfl

theorem advance (phase : Phase) (i : Option Nat) : (∃ t, Next phase i t) ∧
    ∀ t, Next phase i t → Advanced i t := by
  cases i with
  | none =>
    refine ⟨⟨none, trivial⟩, ?_⟩
    intro t h
    cases t
    · trivial
    · cases h
  | some n =>
    obtain ⟨⟨t, ok⟩, used⟩ := incremented phase
    refine ⟨⟨some t, ok⟩, ?_⟩
    intro s h
    cases s with
    | none => cases h
    | some v =>
      have trace := used v h
      cases phase <;> exact (Option.some.inj trace.symm)

theorem high (w phase) : Cutoff.query w phase = some (ceiling w phase) := by
  cases phase with
  | deferred tx => exact (PendingScan.law.2 w tx).1
  | _ => rfl

theorem law : Law := by
  intro w phase
  obtain ⟨⟨s, runs⟩, read⟩ := query w phase
  obtain ⟨⟨n, step⟩, next⟩ := advance phase (picked w phase)
  have eq := high w phase
  obtain ⟨hi, lo, _⟩ := Cutoff.law.2.2.2.2 w
  exact ⟨⟨⟨s, n⟩, runs, step⟩, fun _ h =>
    ⟨read _ h.1, next _ h.2, eq, rfl, (hi phase).symm.trans eq, (lo _).symm⟩⟩

end MVCC.HorizonFrames
