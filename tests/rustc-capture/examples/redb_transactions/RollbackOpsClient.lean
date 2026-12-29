-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollbackOps
import DirectDrainProof

namespace MVCC.RollbackOps.Client
open MemoryOps.Client

def abort : Cancellation.Input := ⟨.explicitAbort, false, none⟩
def dropped : Cancellation.Input := ⟨.implicitDrop, true, none⟩
def empty := discard released

theorem choices :
    Unwind allocated tracked abort [0] empty ∧
    Unwind allocated tracked dropped [0] (discard tracked) ∧
    Restore allocated tracked [0] released ∧
    (result allocated abort).arena.store 0 = none ∧
    (result allocated dropped).arena.store 0 = some [42] := by
  have ls : BitmapPool.Lists BitmapPool.Client.full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  have split := (mark (ls.clear BitmapPool.Client.pair)).clear (Pages.page 1)
  have give : BitmapPool.Give tracked.bitmap (Pages.page 0) released.bitmap :=
    .merge rfl .clear
  have listed : BitmapPool.Contents released.bitmap [BitmapPool.Client.pair] :=
    ⟨(mark split).clear _, .cons (fun _ h => by cases h) .nil⟩
  have order : [0].Perm (Shards.take tracked.privateSet).1 := .refl _
  exact ⟨⟨order, _, .cons give listed .nil, ⟨rfl, rfl⟩, rfl⟩,
    ⟨order, rfl⟩, ⟨[0], .track [], _, rfl, .refl _, .cons give listed .nil, rfl⟩, rfl, rfl⟩

open BitmapPool.Client Pages Reclaim

def resize (failed : Bool) : Cancellation.Input :=
  ⟨.explicitAbort, false, some failed⟩

def single : MemoryOps.State :=
  { discard init with bitmap := BitmapOps.put reserved (page 0) false, free := [page 0] }

-- Remove only the trailing page of the pair. The left half remains
-- free with a different order. The same change on the error path
-- would run the allocator even though storage.resize returned Err.
theorem partialRegion :
    Unwind start init (resize false) [] single ∧
    Unwind start init (resize true) [] (discard init) ∧
    ¬Unwind start init (resize true) [] single ∧
    ¬Unwind start init abort [] single := by
  have listed : BitmapPool.Lists full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  have reserved := mark (listed.clear pair)
  have stop : ∀ r : Cancellation.Input, r.io = false → r.resize ≠ some false →
      ¬Unwind start init r [] single := by
    rintro r clean unchanged ⟨_, ran⟩
    rw [clean] at ran
    obtain ⟨_, given, resized, _⟩ := ran
    cases given
    unfold Adjust at resized
    cases h : r.resize with
    | none => rw [h] at resized; cases resized.2
    | some err =>
      cases err with
      | false => exact unchanged h
      | true => rw [h] at resized; cases resized.2
  refine ⟨⟨.refl _, _, .nil, ?_, rfl⟩,
    ⟨.refl _, _, .nil, ⟨rfl, rfl⟩, rfl⟩, stop _ rfl (by decide), stop _ rfl (by decide)⟩
  have pairBits := listed.clear pair
  have only (p) (free : BitmapOps.used BitmapPool.Client.initial p = false) : p = pair :=
    List.eq_of_mem_singleton ((pairBits p).mp free)
  refine ⟨⟨reserved.clear _, .cons (fun _ h => by cases h) .nil⟩, 0, 1,
    ⟨BitmapPool.Client.initial, 2, ?_, ?_, .more (p := page 1) rfl (.split rfl (.mark rfl)) .endAt⟩, ?_⟩
  · exact fun p => ⟨fun free => ⟨free, by rw [only p free]; exact Nat.le_refl _⟩, And.left⟩
  · intro p free _
    rw [only p free]
    exact Nat.le_refl _
  · rintro _ ⟨_, live⟩
    cases live

end MVCC.RollbackOps.Client
