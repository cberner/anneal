-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AbortExample
import GrowDispatchClient
import UndoLayoutClient

namespace MVCC.AbortExample.Client
open Isolation PublicMap RollbackOps Pages
open GrowDispatch.Client (taken)
open GrantImage.Client (file)
open UndoLayout.Client (grown)
open BitmapPool.Client (full)

def p := GrowDispatch.Client.next
def raw : Blob := List.replicate 128 0
def empty := World.empty ([] : Rows) []
def initialService := PhysicalDriver.initial full []
def service := PhysicalDriver.newWriter initialService
def active := empty.acquire.start
noncomputable def job := afterGrant file empty.acquire initialService taken p raw
def returnedBits := BitmapOps.put taken (page p) false
noncomputable def freed := job.alloc.freed p returnedBits [page p] .ignore

noncomputable def result (io failed : Bool) :=
  if io then discard job.alloc else if failed then discard freed else discard service.alloc

theorem shape : Shape file.size p raw :=
  ⟨by decide, ⟨by decide, by decide, by decide⟩, by rw [raw, List.length_replicate]; decide⟩

theorem listed : BitmapPool.Lists full [] :=
  fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩

theorem afterRelease : BitmapPool.Contents returnedBits [page p] :=
  ⟨(MemoryOps.Client.mark (listed.clear (page p))).clear (page p),
    .cons (fun _ h => by cases h) .nil⟩

theorem give : Free job.work { job.alloc with user := .ignore } [p] freed :=
  .cons .clear afterRelease .nil

-- Drop the second region after returning its one order-one block.
-- The first region has no free blocks and needs no resize loop.
theorem back : SavedAbort.Adjust grown job freed (discard service.alloc) (some false) := by
  refine ⟨?_, ?_, ⟨full, ?_, .endAt⟩, listed, .nil⟩
  · rintro q ⟨bytes, stored⟩
    change Pages.put (Pages.put (fun _ => none) p (some raw)) p none q = some bytes at stored
    cases decEq q p with
    | isTrue eq => subst q; rw [Pages.put, ite_eq_left rfl] at stored; cases stored
    | isFalse ne => rw [Pages.away _ _ ne, Pages.away _ _ ne] at stored; cases stored
  · intro q hit
    have eq := List.eq_of_mem_singleton ((afterRelease.1 q).mp hit)
    rw [eq]
    exact ⟨by decide, by decide⟩
  · intro q
    refine ⟨(fun h => by cases h), ?_⟩
    rintro ⟨hit, keep⟩
    have eq := List.eq_of_mem_singleton ((afterRelease.1 q).mp hit)
    rw [eq] at keep
    exact False.elim (Nat.not_succ_le_zero 0 keep)

theorem late : FileSpace.unused (result false true).free 1 0 ∧
    ¬FileSpace.unused (result false false).free 1 0 := by
  refine ⟨⟨page p, .head _, rfl, by decide, by decide⟩, ?_⟩
  rintro ⟨_, mem, _⟩
  cases mem

end MVCC.AbortExample.Client
