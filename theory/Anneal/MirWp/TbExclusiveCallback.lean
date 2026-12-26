-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveBegin
public import Anneal.MirWp.TbReadPointer
public import Anneal.MirWp.TbReadRelease

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

/-!
The mapper callback protects its mutable environment first and its
shared input second. The two are necessarily on different allocations.
Releasing in registration order leaves the environment available for
the next callback.
-/

variable {s u : StateTb} {aid r p q id : Nat} {tail : List MiriFrameProtectors}
  {a : Allocation} {item : PtrVal} {tv : TbTagVal}

structure Callback (s : StateTb) (aid r p q id : Nat) (tail : List MiriFrameProtectors) : Prop where
  slot : Running s aid r p q
  quiet : Quiet aid tail
  older : Below id tail
  newer : id < s.nextFrameId
  frame : ∃ pair, s.tbState.frames = ⟨id,[(aid,q),pair]⟩ :: tail ∧ Protected s pair

theorem Callback.below (h : Callback s aid r p q id tail) :
    Below s.nextFrameId s.tbState.frames := by
  let ⟨_,frames,_⟩ := h.frame
  rw [frames]
  exact Every.cons h.newer (fun f hf => Nat.lt_trans (h.older f hf) h.newer)

theorem Callback.keep (h : Callback s aid r p q id tail) (stable : Stable s u) :
    Callback u aid r p q id tail := by
  let ⟨pair,frames,tag⟩ := h.frame
  exact ⟨h.slot.keep stable.toPreserve,h.quiet,h.older,Nat.lt_of_lt_of_le h.newer stable.next,
    pair,stable.frames.trans frames,stable.tags tag⟩

theorem Running.ne {pair : AllocId × Nat} (h : Running s aid r p q) (tag : Protected s pair) :
    pair.1 ≠ aid := by
  let ⟨_,_,_,_,_,live,_⟩ := tag
  exact Ne.symm (h.outside.ne live)

theorem Callback.only (h : Callback s aid r p q id tail) :
    miriProtectedTagsOnAlloc aid s.tbState.frames = [q] := by
  let ⟨pair,frames,tag⟩ := h.frame
  have ne := h.slot.ne tag
  unfold miriProtectedTagsOnAlloc
  rw [frames,List.foldl]
  dsimp only [List.foldl]
  rw [nat_beq_refl,no_beq ne]
  exact h.quiet [q]

theorem Running.borrow (h : Running s aid r p q)
    (quiet : Quiet aid tail) (below : Below id tail) (newer : id < s.nextFrameId)
    (frame : s.tbState.frames = ⟨id,[(aid,q)]⟩ :: tail)
    (range : Range s item tv 8) :
    ∃ u t, tbReborrowOnePtr s (some id) .fnEntry true .shared false item tv { isFreeze := true } 8 = .ok (u,t) ∧
      Preserve s u ∧ Range u item t 8 ∧ Callback u aid r p q id tail := by
  have check : miriCheckFrameOpt (some id) s.tbState.frames = .ok () := by
    dsimp only [miriCheckFrameOpt]
    rw [frame,below.find]
  cases range with
  | @backed i _ _ _ alloc parent tag find size =>
    let ⟨u,done,keep,child,frames⟩ :=
      ReadState.reborrow (mode := .fnEntry) tag alloc parent find size check rfl true
    exact ⟨u,_,done,keep,.backed alloc rfl child.plain (by rw [keep.mem,find]) size,
      ⟨h.keep keep,quiet,below,Nat.lt_of_lt_of_le newer keep.next,
        (i,s.nextTag),frames.trans (registered frame below i s.nextTag),child⟩⟩

private theorem frame_tag {st : MiriTbState} {pair : AllocId × Nat}
    (h : Running s aid r p q) (tag : Protected s pair) (away : Away s {s with tbState := st} aid) :
    Protected {s with tbState := st} pair :=
  Tag.frame tag ⟨rfl,rfl,away pair.1 (h.ne tag),Nat.le_refl _⟩

theorem Callback.read (h : Callback s aid r p q id tail) :
    ∃ st, tbAccessMem s (some aid) (some q) 0 8 .read = .ok {s with tbState := st} ∧
      Callback {s with tbState := st} aid r p q id tail ∧
      Away s {s with tbState := st} aid := by
  let ⟨st,done,after,frames,away⟩ := h.slot.read h.only
  let ⟨pair,eq,tag⟩ := h.frame
  exact ⟨st,done,⟨after,h.quiet,h.older,h.newer,
    pair,frames.trans eq,frame_tag h.slot tag away⟩,away⟩

theorem Callback.exit (h : Callback s aid r p q id tail)
    (find : findAllocation aid s.mem.allocations = some a) (live : a.live = true) :
    ∃ st z, miriExitCallFrame s.mem s.tbState id = .ok z ∧
      Away s {s with tbState := st} aid ∧ Preserve {s with tbState := st} {s with tbState := z} ∧
      Owns {s with tbState := z} aid r ∧ z.frames = tail := by
  let ⟨st,first,held,frames,away⟩ := h.slot.release h.only
  let ⟨pair,eq,tag⟩ := h.frame
  let mid := {s with tbState := st}
  have last : Every (Protected mid) [pair] := .cons (frame_tag h.slot tag away) .nil
  let ⟨v,second,stable,fresh⟩ := ReadState.release last
  let z := miriEndCall v.tbState id
  have done : Preserve mid {s with tbState := z} :=
    ⟨fun k => tags_same stable.mem.symm rfl (Nat.le_of_eq fresh) (stable.tags k),
      Nat.le_refl _,Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,stable.untouched,stable.origins⟩
  refine ⟨st,z,?_,away,done,(held.keep done).owns,?_⟩
  · unfold miriExitCallFrame
    rw [eq,h.older.find]
    dsimp only [miriReleaseTagListForward,List.foldl]
    rw [allocation find]
    dsimp only
    rw [live,first]
    change (match miriReleaseTagListForward mid.mem mid.tbState [pair] with
      | .err u err => MiriTbResult.err u err
      | .ok u => .ok (miriEndCall u id)) = _
    rw [second]
  · have current := stable.frames.trans (frames.trans eq)
    dsimp only [z,miriEndCall]
    rw [current,List.foldl]
    dsimp only
    rw [ifTrue (nat_beq_refl id),older_pop h.older]
    rfl

end Exclusive
end Anneal.MirWp.ReadTree
