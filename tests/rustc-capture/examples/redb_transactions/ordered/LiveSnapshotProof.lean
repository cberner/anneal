-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveSnapshotClient
import LiveDriverProof

namespace MVCC.LiveSnapshot
open Isolation PublicMap PublicIsolation LiveDriver
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State}
  {c d r : RangeLog.Ledger} {xs ys : List Item}

theorem chain (past : Run f x s xs y t c d) (next : Run f y t ys z u d r) :
    Run f x s (xs ++ ys) z u c r := by
  induction next with
  | nil =>
    rw [List.append_nil]
    exact past
  | snoc _ step tick ih =>
    rw [← List.append_assoc]
    exact .snoc (ih past) step tick

theorem compare (driver : LiveDriver.Law) (before : PublicSnapshot.Acquisition f x s c)
    (ready : Ready f x.acquire s) : Agreement f x s c := by
  obtain ⟨n, dir, h, v, stored, view, each, both⟩ := before.2.2
  have replay := ((driver f).2 _ _ ready).2
  have keep : ∀ xs y t d g a, Keeps f x s c xs y t d g a →
      PublicSnapshot.Survives f x s (xs.map Item.op) y t g a c d :=
    fun _ _ _ _ _ _ done => ⟨(replay _ _ _ _ _ done.1).operations, done.2⟩
  refine ⟨n, dir, h, v, stored, view, ?_, ?_⟩
  · intro xs y t d g a done
    have retained := each _ _ _ _ _ _ (keep _ _ _ _ _ _ done)
    refine ⟨replay _ _ _ _ _ done.1, retained, ?_⟩
    intro q valid b
    rw [← retained.legal q valid b]
    exact ⟨fun ask => ⟨ask.1.2, ask.2⟩, fun ask => ⟨⟨trivial, ask.1⟩, ask.2⟩⟩
  · intro xs y t d g a zs z u r k b left right
    exact both _ _ _ _ _ _ _ _ _ _ _ _ (keep _ _ _ _ _ _ left) (keep _ _ _ _ _ _ right)

theorem openRead (driver : LiveDriver.Law) (readers : ReaderLive.Law)
    (ready : Ready f x s) (vacant : RangeLog.Vacant c x.db.readers.next) :
    CanRead f x s c := by
  refine ⟨readers.1 x (.build true) (.inr rfl), ?_⟩
  intro stack run
  have called : Invoke f x s x.acquire s (.acquire stack (.build true)) := by
    refine ⟨run, ?_, rfl⟩
    rw [GuardOps.attempt]
    cases x.current.user.root <;> rfl
  have seen := ((driver f).2 _ _ ready).1 _ _ _ called
  have opened : ReaderLive.Derived f x s stack (.build true) := seen.observed.1
  exact ⟨.snoc .nil called (.quiet (ReaderLive.quiet _ _)), opened,
    seen.observed.2.1, seen.observed.2.2, seen.after,
    compare driver (opened.success rfl c vacant) seen.after⟩

theorem law (driver : LiveDriver.Law) (readers : ReaderLive.Law) : Law := by
  refine ⟨fun _ _ _ _ => openRead driver readers, ?_⟩
  intro f pool bits xs x s c init past
  have replay := ((driver f).2 _ _ ((driver f).1 _ _ init)).2
  have before := replay _ _ _ _ _ past
  have high := before.history.fresh (fun _ _ _ => rfl)
  have read := openRead driver readers before.ready (high _ (Nat.le_refl _))
  refine ⟨before, read, ?_⟩
  intro stack run ys y t d next
  exact replay _ _ _ _ _ (chain (chain past (read.2 stack run).beginRead) next)

end MVCC.LiveSnapshot
