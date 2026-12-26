-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafGrow
public import Anneal.MirSymExec.V2.Program.Reclaim

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec (Fresh Restored)

variable {s u z : StateTb} {id : Nat} {tail : List MiriFrameProtectors}

/-- A comparison may allocate the two decoded integers on the stack.
Future allocation ids cannot be protected by older callers. -/
structure Safe (s : StateTb) : Prop where
  restored : Restored s.callerMem s.mem
  clear : ∀ id, s.mem.nextAllocId ≤ id → miriProtectedTagsOnAlloc id s.tbState.frames = []

theorem Safe.fresh (h : Safe s) : Fresh s.mem := h.restored.2.1

private theorem clear_frame (top : Top s id tail) (fresh : Fresh s.mem)
    (key : Nat) (bound : s.mem.nextAllocId ≤ key) :
    miriProtectedTagsOnAlloc key s.tbState.frames = miriProtectedTagsOnAlloc key tail := by
  let ⟨tags,frames,_,_,known⟩ := top
  have skip : tags.foldl (fun acc p =>
      if Nat.beq p.1 key then acc ++ [p.2] else acc) [] = [] := by
    refine ReadTree.Every.fold (inv := fun xs => xs = []) known rfl ?_
    intro xs p empty ok
    let ⟨a,_,_,found,_⟩ := ok
    have lt := fresh a (findAllocation_mem found)
    rw [allocation_id found] at lt
    rw [no_beq (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt bound))]
    exact empty
  unfold miriProtectedTagsOnAlloc
  rw [frames,List.foldl,skip]

theorem Safe.start (top : Top s 1 []) (restored : Restored s.callerMem s.mem) : Safe s :=
  ⟨restored,fun k hk => clear_frame top restored.2.1 k hk⟩

theorem Safe.enter (safe : Safe s) (pres : Preserve s u)
    (top : Top u s.nextFrameId s.tbState.frames) : Safe u := by
  have restored : Restored u.callerMem u.mem := by
    rw [pres.mem,pres.caller]
    exact safe.restored
  refine ⟨restored,?_⟩
  intro k hk
  rw [clear_frame top restored.2.1 k hk]
  rw [pres.mem] at hk
  exact safe.clear _ hk

/-- The result of a full comparison can include dead stack slots. Each
original allocation remains accessible, and the caller can still recover
its exact original bytes at the outer return. -/
structure Advance (s u : StateTb) : Prop where
  grow : Grows s u
  next : s.nextFrameId ≤ u.nextFrameId
  caller : u.callerMem = s.callerMem
  alloc : s.mem.nextAllocId ≤ u.mem.nextAllocId
  restore : ∀ {cm}, Restored cm s.mem → Restored cm u.mem

structure Progress (s u : StateTb) : Prop extends Advance s u where
  frames : u.tbState.frames = s.tbState.frames

theorem Advance.preserve (h : Preserve s u) : Advance s u :=
  ⟨Grows.ofPreserve h,h.next,h.caller,by rw [h.mem]; exact Nat.le_refl _,
    fun r => by rw [h.mem]; exact r⟩

theorem Advance.trans (h : Advance s u) (k : Advance u z) : Advance s z :=
  ⟨h.grow.trans k.grow,Nat.le_trans h.next k.next,k.caller.trans h.caller,
    Nat.le_trans h.alloc k.alloc,fun r => k.restore (h.restore r)⟩

theorem Progress.stable (h : Stable s u) : Progress s u :=
  ⟨.preserve h.toPreserve,h.frames⟩

theorem Progress.refl (s : StateTb) : Progress s s := .stable (.refl _)

theorem Progress.trans (h : Progress s u) (k : Progress u z) : Progress s z :=
  ⟨h.toAdvance.trans k.toAdvance,k.frames.trans h.frames⟩

theorem Progress.safe (h : Progress s u) (p : Safe s) : Safe u := by
  refine ⟨?_,?_⟩
  · rw [h.caller]
    exact h.restore p.restored
  · intro k hk
    rw [h.frames]
    exact p.clear k (Nat.le_trans h.alloc hk)

theorem Progress.top (h : Progress s u) (top : Top s id tail) : Top u id tail := by
  let ⟨tags,eq,lt,below,protect⟩ := top
  exact ⟨tags,h.frames.trans eq,Nat.lt_of_lt_of_le lt h.next,below,
    fun p hp => h.grow.tags (protect p hp)⟩

theorem Progress.below (h : Progress s u) (older : Below s.nextFrameId s.tbState.frames) :
    Below u.nextFrameId u.tbState.frames := by
  rw [h.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (older f hf) h.next

theorem pop {prior : StateTb} {p : Program} {slots : List LocalSlot}
    {k : Link} {target dst : Nat} {tys : List MirTy} {ls ls' : List LocalSlot}
    {ts ts' : List TbTagVal} {ty : MirTy} {x : Val} {tag : TbTagVal} {old : Option Val}
    (keep : Advance prior s) (top : Top s prior.nextFrameId prior.tbState.frames)
    (plain : ∀ u : StateTb, tbRetireSlots u slots = .ok u)
    (fit : checkValV2 x ty = true)
    (dest : ∀ u, resolvePlaceDestTb tys ls ts u (localPlace dst) ty = .ok (imm dst, u))
    (prev : get ls dst = some (.immediate old))
    (wr : set ls dst (live x) = some ls') (tags : set ts dst tag = some ts')
    (ret : evalStepTbWithState p ({} : TbProgramMeta) 0 s =
      retDirect s prior.nextFrameId slots k id target dst tys ls ts ty x tag) :
    ∃ u, Steps p s (k.atPc u id target 0 ls' ts') ∧ Progress prior u := by
  let ⟨u,done,stable,frames⟩ := clean top plain
  refine ⟨u,Steps.one ?_,keep.trans (.preserve stable),frames⟩
  unfold evalStepTbWith
  rw [ret]
  unfold retDirect
  rw [done]
  dsimp only
  rw [write_at fit (dest u) prev wr tags]

end U64
end Search
