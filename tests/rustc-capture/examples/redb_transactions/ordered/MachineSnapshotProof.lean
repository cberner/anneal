-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineSnapshotClient
import MachineHistoryProof

namespace MVCC.MachineSnapshot
open PublicMap PublicIsolation MachineHistory
open GuardOps (State)

variable {f : File} {x : State} {s : ServiceOps.State} {c : RangeLog.Ledger}

theorem compare (live : LiveDriver.Law) (writes : WriteDirectory.Law)
    (ready : LiveDriver.Ready f x.acquire s)
    (before : PublicSnapshot.Compare f x s c) : Agreement f x s c := by
  obtain ⟨n, dir, h, v, stored, view, each, both⟩ := before
  have path := (MachineHistory.law live writes).1 f x.acquire s
  have keep : ∀ xs y t d g a, Keeps f x s c xs y t d g a →
      PublicSnapshot.Survives f x s (xs.map Item.op) y t g a c d :=
    fun _ _ _ _ _ _ done => ⟨(path _ _ _ _ _ ready done.1).steps, done.2⟩
  exact ⟨n, dir, h, v, stored, view, fun _ _ _ _ _ _ done =>
    ⟨path _ _ _ _ _ ready done.1, each _ _ _ _ _ _ (keep _ _ _ _ _ _ done)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ left right =>
      both _ _ _ _ _ _ _ _ _ _ _ _ (keep _ _ _ _ _ _ left) (keep _ _ _ _ _ _ right)⟩

theorem law (live : LiveDriver.Law) (writes : WriteDirectory.Law)
    (maps : PublicSnapshot.Law) : Law := by
  intro f pool bits xs x s c init past
  have replay := (MachineHistory.law live writes).2 _ _ _ _ _ _ _ init past
  have fromStart := (MachineHistory.law live writes).2 f pool bits
  have prepare := (OpenImage.law live).1 x (.build true)
  refine ⟨replay, ⟨fun call => (prepare.mp call).2,
    fun room => prepare.mpr ⟨.inr rfl, room⟩⟩, ?_⟩
  intro M N E i r success start
  have read := (OpenImage.law live).2 _ _ _ _ i r start
  have beginRead : Run f x s [entry x s i r] x.acquire s c c := by
    refine .snoc .nil (op := .acquire i r) ⟨start, ?_, rfl⟩
      (.quiet (ReaderLive.quiet _ _))
    rw [success, GuardOps.attempt]
    cases x.current.user.root <;> rfl
  have ready := (MachineHistory.replay live writes replay.ready beginRead).ready
  have actual := read.2.2 f s replay.ready
  have room := read.1
  rw [success] at actual room
  have shared := (maps _ _ _ _ _ _ _ init replay.steps).2.2.2
  refine ⟨⟨room, beginRead, actual, ready, compare live writes ready shared⟩, ?_⟩
  exact fun _ _ _ _ next => fromStart _ _ _ _ init (chain (chain past beginRead) next)

end MVCC.MachineSnapshot
