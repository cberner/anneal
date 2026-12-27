-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanDispatch
public import PlanQuery

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

namespace Frame

variable {s u : StateTb} {ptr : PtrVal} {tag loan : TbTagVal} {size : Nat}

theorem answer (f : Frame) (n b : Nat) (t : TbTagVal)
    (keep : Preserve s u) (top : Top u s.nextFrameId s.tbState.frames)
    (small : size < Retained.limit) :
    ∃ z, Stable s z ∧
      returnQueryTb f.prog body_7 (f.topCall u n b ptr tag s.nextFrameId [t])
          (entered s.nextFrameId ptr [t]) (f.queryParent n b ptr tag) f.k.rest (usize size) =
        .step (f.afterService z n b ptr tag size) := by
  let last := f.resuming u n b ptr tag s.nextFrameId [t] size
  have prep : Stable u last := overlay _ _
  let ⟨z,done,stable,_⟩ := restore (prep.top top) (slots := results ptr size)
    (fun _ => rfl) (keep.trans prep.toPreserve) rfl
  have store : writePlaceTb f.method.locals (f.accessSlots n b (live (.ptr ptr)))
      (f.serviceTags .none tag) z (localPlace 17) unsigned (usize size) .none =
        .ok (f.serviceSlots n b (word size) unset (live (.ptr ptr)),f.serviceTags .none tag,z) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact write_at (valid small) rfl rfl rfl rfl
  refine ⟨z,stable,?_⟩
  rw [f.resume]
  unfold retDirect
  rw [done]
  dsimp only
  rw [store]
  rfl

theorem invoke (f : Frame) (n b : Nat) (tag : TbTagVal)
    (outer : f.k.rest = []) (small : size < Retained.limit)
    (mem : validCallerMemory (frameMemory s) = true) (resident : Located s.mem ptr)
    (key : Ref s token (.ptr ptr) loan) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Stable s z ∧ Exact (contracts size) f.prog (f.calling s n b ptr tag loan)
        (.step (f.afterService z n b ptr tag size)) := by
  let cur := f.calling s n b ptr tag loan
  let parent := f.queryParent n b ptr tag
  have ready : Stable s cur := overlay _ _
  have args : Params cur [tokenRef] [.ptr ptr] [loan] :=
    .shared (key.live.keep ready.toPreserve) .nil
  let ⟨u,ts,pushed,keep,top,params⟩ := enter (pm := { bodyMeta := [] })
    (s := cur) (p := f.prog) (id := 7)
    (body := body_7) parent f.k.rest (localPlace 17) (some 6) rfl rfl rfl
    (refArgs resident (key.keep ready.toPreserve)) below args
  cases params with
  | plain bad _ => cases bad
  | @shared _ _ t _ _ _ _ tail =>
    cases tail
    let callee := entered s.nextFrameId ptr [t]
    let next := f.topCall u n b ptr tag s.nextFrameId [t]
    have moved : Preserve s next :=
      (ready.toPreserve.trans keep).trans (overlay _ _).toPreserve
    have found : Located next.mem ptr := by rw [moved.mem]; exact resident
    have ok : validCallerMemory (frameMemory next) = true := by
      unfold frameMemory
      rw [moved.mem]
      exact mem
    let ⟨z,same,done⟩ := f.answer (ptr := ptr) (tag := tag) n b t
      (ready.toPreserve.trans keep) top small
    have start : startQueryTb f.prog cur = some (body_7,.step next) := by
      rw [f.dispatch n b outer]
      rw [pushed]
      rfl
    exact ⟨z,same,Exact.query (f := callee) (caller := parent) (rest := f.k.rest)
      (vs := [.ptr ptr]) (f.deferred n b) start rfl (select size) rfl rfl
      (input found (key.keep moved) ok) (output ok small) done⟩

theorem consult (f : Frame) (n b : Nat)
    (outer : f.k.rest = []) (small : size < Retained.limit)
    (mem : validCallerMemory (frameMemory s) = true) (resident : Located s.mem ptr)
    (key : Source f s ptr tag) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Stable s z ∧ Path (contracts size) f.prog (f.atService s n b)
      (f.afterService z n b ptr tag size) := by
  let ⟨u,t,pre,stable,ref⟩ := f.sourceBorrow n b key
  have valid : validCallerMemory (frameMemory u) = true := by
    unfold frameMemory
    rw [stable.mem]
    exact mem
  have located : Located u.mem ptr := by rw [stable.mem]; exact resident
  have before : Below u.nextFrameId u.tbState.frames := by
    rw [stable.frames]
    exact fun v h => Nat.lt_of_lt_of_le (below v h) stable.next
  let ⟨z,keep,edge⟩ := f.invoke n b tag outer small valid located ref before
  exact ⟨z,stable.trans keep,.tail (.lift pre) edge⟩

end Frame
end Removals.Plan
