-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import JointVerify

namespace TransactionInsert
open MVCC MVCC.PublicMap MVCC.PageEvents MVCC.Reclaim MVCC.TableBytes
open GrantFrames.Client (begin init)
open BitmapPool.Client (full)

-- Exercise the byte-slice caller's small buffer. This is a local
-- allocation test, not a supported database creation page size.
def file : File := ⟨64, [84], fun _ _ _ _ _ => False, fun _ _ _ => False⟩

def grew (p : Nat) := BitmapOps.put full (Pages.page p) false
def allocated (p : Nat) := BitmapOps.put (grew p) (Pages.page p) true

noncomputable def written (h : Work) (a : FirstWrite.Seed) :=
  h.issue (api file).config (number a.page) (decode (a.image file)) []

def tracked (x : MemoryOps.State) (p : Nat) :=
  x.issued p (allocated p) [] (.track [p])

theorem results : Joint.Results := by
  obtain ⟨_, _, _, _, _, _, _, _, joined⟩ := Joint.verify
  exact joined

theorem empty : Sound (api file).config 0 1 begin ∧
    MemoryOps.Aligned (api file).config begin init := by
  have inv : Inventory file.size 0 begin.disk := by
    refine ⟨⟨⟨by decide, (fun _ _ h => by cases h), ?_⟩, .nil, ?_⟩,
      fun _ _ h => by cases h⟩
    · rintro _ _ ⟨_, e⟩
      cases e
    · intro _ h
      cases h
  exact ⟨Sound.start inv _, rfl, Buddy.reflexive _ _,
    (fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩),
    ⟨_, Shards.initial 1⟩, .nil, fun _ h => by cases h⟩

-- One header and four base pages per region. Both the directory
-- and row use index one. They address different extents because
-- the requested byte counts give different orders.
def job (bytes : Nat) : GrantImage.Job :=
  ⟨⟨64, 320, 64⟩, bytes, 0, 1, .policy false, false⟩

theorem fullAgain (p : Nat) : allocated p = full := by
  funext r d q i
  unfold allocated grew BitmapOps.put BitmapOps.edit full
  dsimp only
  split
  · dsimp only
    cases decide (i = (Pages.page p).index % 64) <;> rfl
  · rfl

end TransactionInsert
