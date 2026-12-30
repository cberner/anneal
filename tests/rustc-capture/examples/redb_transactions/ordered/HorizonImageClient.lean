-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonImage
import HorizonDeviceProof
import HorizonFramesProof

namespace MVCC.HorizonImage
open Reclaim HorizonFrames

abbrev Replay := ReplayDevice.Tracked HorizonDevice.State

theorem source (w : Window) (p : Phase) : ∃ i : Calls Replay, Reading w p i := by
  obtain ⟨a, pins⟩ := (HorizonDevice.law.pins (referenced w)).available
  cases p with
  | after _ => exact ⟨.after a, pins⟩
  | durable _ =>
    obtain ⟨b, current⟩ := (HorizonDevice.law.active (referenced w).head?).available
    exact ⟨.durable a b, pins, current⟩
  | deferred _ =>
    obtain ⟨q, pending⟩ :=
      (HorizonDevice.law.pending (PendingScan.table w) (referenced w)).available
    obtain ⟨t, unprocessed⟩ := (HorizonDevice.law.work (work w)).available
    exact ⟨.deferred q t t, pending, unprocessed, unprocessed⟩

theorem incremented (p : Phase) (id : Option Nat) : ∃ i : Option (Input Replay), Advance p id i := by
  cases id with
  | none => exact ⟨none, trivial⟩
  | some n =>
    obtain ⟨a, h⟩ := (HorizonDevice.law.advance p n).available
    exact ⟨some a, h⟩

theorem returned {M w p} {i : Calls M} {t}
    (input : Reading w p i) (path : HorizonFrames.Query w p t) :
    ReadBack w p i t := by
  cases p <;> cases i <;> cases t <;> try contradiction
  · exact ⟨(HorizonDevice.law.pins _).bound _ _ input.1 _ path.1,
      (HorizonDevice.law.active _).bound _ _ input.2 _ path.2⟩
  · exact ⟨(HorizonDevice.law.pending _ _).bound _ _ input.1 _ path.1,
      (HorizonDevice.law.work _).bound _ _ input.2.1 _ path.2.1,
      (HorizonDevice.law.work _).bound _ _ input.2.2 _ path.2.2⟩
  · exact (HorizonDevice.law.pins _).bound _ _ input _ path

end MVCC.HorizonImage
