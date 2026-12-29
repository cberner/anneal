-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePost
import DirectDrainProof

namespace MVCC.NativePost.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post
open NativePrepare.Client

theorem table : QueueIndex.Published primary file Post.rows := by
  refine ⟨rfl, rfl, ?_⟩
  intro p
  cases Nat.decEq p 0 with
  | isTrue eq => subst p; rfl
  | isFalse ne =>
    have absent : QueueIndex.retired primary.disk .data p = none := by
      cases e : QueueIndex.retired primary.disk .data p with
      | none => rfl
      | some k =>
        let ⟨_, entry, _, stamp⟩ := (QueueIndex.fromJournal _ _ _ _).mp e
        exact False.elim (ne (retirement entry stamp).1)
    rw [absent]
    simp [QueueIndex.locations, Post.rows, ne]

def stage := prepare primary (Writers.start primary.db) db (.epilogue sentinel)
  (fun _ _ => False)
def released := ready.returned stage 0 free [Pages.page 0]
def busy := BitmapOps.put free (Pages.page 0) true
def returned := { released with alloc := released.alloc.issued 0 busy [] .closed }
def final := DirectDrain.hand returned 3 (.epilogue sentinel) []

theorem bitmap : BitmapPool.Release (ready.alloc.arena primary.work) bits
    0 free [Pages.page 0] := by
  have ls : BitmapPool.Lists bits [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact ⟨.next .nil .give, ls.clear _, .cons (fun _ h => by cases h) .nil⟩

-- The two errors return the same residual to the caller. Only the
-- error after the first row leaves page 0 free.
theorem interrupted :
    RunPost db primary ready sentinel (.extract false) scanError ready ∧
    RunPost db primary ready sentinel (.extract false)
      (Driver.interrupted primary { primary.work with disk := swept.disk }) released ∧
    scanError.store 0 = some (data 40) ∧ swept.disk.arena.store 0 = none :=
  ⟨.interrupted (ps := []) (ids := []) 0 table rfl (.start [] rfl),
   .interrupted (ps := [0]) (ids := [2]) 1 table rfl
      (.callback (.start (x := ready) (g := stage) [] rfl) 0 bitmap), rfl, rfl⟩

theorem write :
    NativePrepare.Finish db primary.start (Writers.start primary.db)
      (.epilogue sentinel) extra ready returned := by
  have take : MemoryOps.Call cfg swept released.alloc recycled returned.alloc none :=
    .issue (data := false) 0 raw
      ⟨.next .nil (.take (p := Pages.page 0) (hints := []) rfl),
        MemoryOps.Client.mark bitmap.2.1, .nil⟩
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl
  have src : QueueJournal.Source primary.start.now
      (extra.plan primary.start (.epilogue sentinel)) recycled.disk ⟨[], []⟩ [] := by
    refine ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    exact fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩
  have first : ServiceOps.Run cfg stage primary.start.work ready swept released [0] :=
    .callback (.start (x := ready) (g := stage) [] rfl) 0 bitmap
  exact ⟨.system first take (fun _ e => by cases e),
    ⟨extracted.data, extracted.system, extracted.onlySystem⟩,
    .after sentinel feed [] rfl rfl src rfl rfl⟩

theorem twice :
    RunPost db primary ready sentinel (.freed false 0 [] (.save page0 false false .done))
      post final ∧ final.pending.pages 0 = true ∧ final.pending.post 0 = true ∧
      Shards.contains final.alloc.privateSet 0 = false :=
  ⟨.scanned (ps := [0]) (ids := [2]) table rfl
    (.save .done (by intro h; cases h) write .done), rfl, rfl, rfl⟩

end MVCC.NativePost.Client
