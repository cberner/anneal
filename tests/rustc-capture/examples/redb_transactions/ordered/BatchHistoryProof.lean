-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchHistoryClient
import BatchDurable

namespace MVCC.BatchHistory
open Reclaim Isolation PublicMap LiveDriver Materialize.Batch
open RangeLog (blank)

theorem law (driver : LiveDriver.Law) (readers : ReaderLive.Law) : Law := by
  have initial := prior driver readers
  obtain ⟨a, first⟩ := deferred
  have begun : Invoke schema published held writer pending (.service .start) :=
    ⟨trivial, .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩⟩
  have assign : Invoke schema writer pending issued pending (.service .admin) :=
    (Materialize.law _ _ _ ready).2.2.2 schema pending next rfl
  obtain ⟨b, last, bytes, input⟩ := Materialize.Batch.durable
  have one : Run schema start service [_] published held blank blank :=
    .snoc .nil first (.quiet trivial)
  have both := ((one.snoc begun (.quiet trivial)).snoc assign (.quiet trivial)).snoc
    last (.quiet trivial)
  have checks := ((driver schema).2 _ _ initial).2 _ _ _ _ _ both
  obtain ⟨old, newKey, stale, _⟩ := boundary Materialize.law
  refine ⟨schema, start, service, published, held, pending, a, b, closed, cleared, ?_⟩
  dsimp only
  rw [bytes, input]
  exact ⟨initial, rfl, both, checks, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    old, stale, table, (finalKey 400).trans newKey, _, rfl⟩

end MVCC.BatchHistory
