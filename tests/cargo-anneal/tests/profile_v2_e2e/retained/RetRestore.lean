-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetContext

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

open Anneal.MirSymExec.V2
open Anneal.MirSymExec.V2.ProgramExec (Restored stackAlloc extend)

variable {a : Arguments} {base s : StateTb} {parent child : TbTagVal} {bs : List AllocByte}
  {fmt : Layout} {raw : Bytes} {n i : Nat}

private theorem suffix_shape {cm : CallerMemory} (source : Restored cm base.mem)
    (h : Snapshot a base child bs s) (trees : List MiriAllocTree) :
    (ReadState.retire s base.mem.nextAllocId
      (stackAlloc base.mem envLayout bs true) trees).mem = extend base.mem envLayout bs false := by
  have replace := ProgramExec.replace_extend source.2.1 envLayout bs bs true false
  dsimp only [ReadState.retire]
  rw [h.mem]
  exact congrArg (fun xs => MemoryState.mk (base.mem.nextAllocId+1) xs base.mem.exposedAllocs)
    replace

theorem Position.finish (ctx : Context a base fmt raw n parent child bs)
    (pos : Position a base n child bs s i []) :
    ∃ t, deallocateLocalTb s (.indirect ⟨base.mem.nextAllocId,0⟩) = .ok t ∧
      Restorable a base t ∧ Page t a.handle fmt raw n := by
  have clear : miriProtectedTagsOnAlloc base.mem.nextAllocId s.tbState.frames = [] := by
    rw [pos.frames]
    exact ctx.quiet.none
  have snap := pos.snapshot
  have found := snap.find ctx.safe
  let ⟨trees,done,other⟩ := pos.owns.retire snap.root clear found rfl rfl ctx.size
  let t := ReadState.retire s base.mem.nextAllocId (stackAlloc base.mem envLayout bs true) trees
  have g : Grows base t := snap.grows.retire ctx.safe.free found other
  have below : Below t.nextFrameId t.tbState.frames := by
    change Below s.nextFrameId s.tbState.frames
    rw [pos.frames]
    exact fun _ h => Nat.lt_of_lt_of_le (ctx.safe.below _ h) snap.next
  have leaf := ctx.src.grow g
  have ids := g.query (k := .indices) ctx.resident ctx.safe.ids
  have handle := leaf.ref (ctx.safe.leaf.live.grow g) ctx.safe.leaf.check
  have alloc : base.mem.nextAllocId ≤ t.mem.nextAllocId := by
    change base.mem.nextAllocId ≤ s.mem.nextAllocId
    rw [snap.mem]
    exact Nat.le_succ _
  have shape : t.mem = extend base.mem envLayout bs false :=
    suffix_shape ctx.safe.safe.restored snap trees
  have step : Search.U64.Progress base t :=
    ⟨⟨g,snap.next,snap.caller,alloc,
      fun src => by rw [shape]; exact src.extend_dead envLayout bs⟩,pos.frames⟩
  exact ⟨t,done,⟨⟨handle,ids,below⟩,step,step.safe ctx.safe.safe,
    .inr ⟨bs,ctx.size,shape⟩⟩,leaf.page⟩

end Removals
