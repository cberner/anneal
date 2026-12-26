-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanInvoke
public import Advance

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Search (Grows)
open Search.U64 (Progress)
open Anneal.Redb.LeafField

variable {s u : StateTb} {ptr : PtrVal} {tag : TbTagVal} {f : Frame}

/-- Stack growth cannot alter a resident allocator token. -/
theorem Located.grow (h : Located s.mem ptr) (g : Grows s u) :
    Located u.mem ptr := by
  let ⟨id,a,bytes,aid,find,rest⟩ := h
  exact ⟨id,a,bytes,aid,g.find find,rest⟩

theorem Located.preserve (h : Located s.mem ptr) (g : Grows s u) :
    refValidInMemTb u.mem .shared token (.ptr ptr) { isFreeze := true } none [] =
    refValidInMemTb s.mem .shared token (.ptr ptr) { isFreeze := true } none [] := by
  let ⟨id,a,bytes,aid,find,data,_⟩ := h
  change refValidInMem u.mem .shared token (.ptr ptr) =
    refValidInMem s.mem .shared token (.ptr ptr)
  unfold refValidInMem
  dsimp only
  rw [show layoutOfTyV2 token = some ⟨24,3⟩ from rfl,aid]
  dsimp only
  rw [find,g.find find]
  dsimp only
  rw [data]
  rfl

theorem Frame.Source.grow (h : Source f s ptr tag) (g : Grows s u)
    (located : Located s.mem ptr) : Source f u ptr tag := by
  let ⟨aid,off,shape,range,field,tagOk⟩ := h.resident
  let ⟨a,base,rest⟩ := field.backing
  refine ⟨⟨g.shared h.key.live,?_,h.key.check⟩,aid,off,shape,g.range range,
    ⟨field.layout,field.fits,a,g.inMemory base,rest⟩,?_⟩
  · rw [located.preserve g,h.key.valid]
  · change TbTagVal.ptrTag (tbLookupMemTag aid (startByte off 1) u.memTags) = _
    rw [g.stored base.find]
    exact tagOk

/-- Deletion accounting may have appended a retired slot. Use the
preserved allocator and memory invariants at the external call. -/
theorem Frame.afterCount (f : Frame) (n b : Nat) {size : Nat}
    (outer : f.k.rest = []) (small : size < Retained.limit)
    (mem : validCallerMemory (frameMemory s) = true) (pos : 0 < s.mem.nextAllocId)
    (safe : Search.U64.Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (resident : Located s.mem ptr) (key : Source f s ptr tag)
    (later : Progress s u) (slot : MapperSlot s.mem u.mem) :
    ∃ z, Progress s z ∧ Path (contracts size) f.prog (f.atService u n b)
      (f.afterService z n b ptr tag size) := by
  let ⟨z,stable,steps⟩ := f.consult (s := u) n b outer small (slot.valid mem safe.fresh pos)
    (resident.grow later.grow) (key.grow later.grow resident) (later.below below)
  exact ⟨z,later.trans (.stable stable),steps⟩

end Removals.Plan
