-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepare
import SweepClient
import QueueJournalProof

namespace MVCC.NativePrepare.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post

-- Use the actual little-endian key and PageList for retirement 2.
-- The last holder dropped before opening writer 3. The old root at
-- page 0 should be extracted by the first sweep of writer 3.
def file : QueueIndex.File := [([2, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
def input : QueueIndex.Input := ⟨file, [], []⟩
def bits := BitmapPool.Client.full
def start : ServiceOps.State := ⟨⟨bits, [], Shards.empty, .track [], [], [], []⟩,
  Unpersisted.clear⟩
def ready := shut start.alloc start
def b := { reclaim with present := QueueIndex.present [] }
def g := prepare prepared third db (.normal .immediate) b.present
def free := BitmapOps.put bits (Pages.page 0) false
def done := ready.returned g 0 free [Pages.page 0]
def feed : QueueStore.Feed := ⟨[], []⟩
def request : QueueStore.Durable := ⟨false, [], feed, []⟩

theorem valid : Valid db unpinned.start :=
  (releasedEarly.history.verify (Maps.laws dir ord) init).1

theorem before : Linked db unpinned.start start := by
  have ls : BitmapPool.Lists bits [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact ⟨⟨⟨rfl, Buddy.reflexive _ _, ls, ⟨_, Shards.initial _⟩,
    .nil, fun _ h => by cases h⟩, Unpersisted.reset valid.sound.inventory⟩,
    (fun _ hit => by cases hit), fun _ => rfl⟩

theorem directory :
    Directory db unpinned.start caller start (root 1) (some (root 1))
      unpinned.start.work start.alloc [] :=
  ⟨rfl, (fun h => by cases h), .nil, ⟨[], rfl, .refl _⟩, rfl, rfl, leaf (p := 1) (v := 44) rfl⟩

theorem loaded : QueueIndex.Loaded prepared .immediate input rows [] := by
  refine ⟨rfl, rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro p
    cases Nat.decEq p 0 with
    | isTrue eq => subst p; rfl
    | isFalse ne =>
      have absent : QueueIndex.expected prepared .immediate .data p = none := by
        cases e : QueueIndex.expected prepared .immediate .data p with
        | none => rfl
        | some k =>
          let ⟨_, _, entry, _, stamp, _⟩ := (QueueIndex.membership _ _ _ _ _).mp e
          exact False.elim (ne (retirement entry stamp).1)
      rw [absent]
      simp [QueueIndex.locations, Post.rows, ne]
  · intro p
    cases e : QueueIndex.expected prepared .immediate .system p with
    | none => rfl
    | some k =>
      let ⟨a, _, entry, family, stamp, _⟩ := (QueueIndex.membership _ _ _ _ _).mp e
      have eq := (retirement entry stamp).2.1
      subst a
      cases family

theorem scanned : Scanned prepared .immediate ready none b :=
  ⟨input, rows, [], ⟨[[0]], [2]⟩, ⟨[], []⟩, ⟨[0], [[]], Unpersisted.clear⟩,
    loaded, rfl, rfl, rfl⟩

theorem finished : Finish db prepared third (.normal .immediate) b ready done := by
  have ls : BitmapPool.Lists bits [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  have openPage : BitmapPool.Release (ready.alloc.arena prepared.work) bits
      0 free [Pages.page 0] :=
    ⟨.next .nil .give, ls.clear _, .cons (fun _ h => by cases h) .nil⟩
  have source : QueueJournal.Source prepared.now (b.plan prepared (.normal .immediate))
      b.finalWork.disk ⟨[], []⟩ [] := by
    refine ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    exact fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩
  exact ⟨.callback (.start (x := ready) (g := g) [] ⟨rfl, .nil,
      fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩⟩) 0 openPage,
    ⟨fun _ h => .inr ⟨rfl, h⟩, ⟨rfl, fun _ h => False.elim (vacant h)⟩,
      fun h => by cases h⟩,
    .durable request [] rfl source rfl rfl⟩

end MVCC.NativePrepare.Client
