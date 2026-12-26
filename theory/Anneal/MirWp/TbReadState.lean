-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadSegments
public import Anneal.MirWp.TbFraming

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

/-!
A shared pointer needs a tracked allocation, a tag in its tree and a bound
separating existing tags from fresh ones. No hypothesis about the shape of
unrelated allocations is needed. A tag protected by a call is a non-root.
-/

def Tag (s : StateTb) (aid t : Nat) (child : Bool := false) : Prop :=
  ∃ a r tree, findAllocation aid s.mem.allocations = some a ∧ a.live = true ∧
    Live s.tbState aid r a.bytes.length tree ∧ Known tree t ∧
    (∀ u, Known tree u → u < s.nextTag) ∧ (child = true → t ≠ r)

def Protected (s : StateTb) (pair : AllocId × Nat) :=
  Tag s pair.1 pair.2 true

def Below (id : Nat) := Every (fun f : MiriFrameProtectors => f.frameId < id)

def Top (s : StateTb) (id : Nat) (tail : List MiriFrameProtectors) : Prop :=
  ∃ tags, s.tbState.frames = ⟨id, tags⟩ :: tail ∧ id < s.nextFrameId ∧
    Below id tail ∧ Every (Protected s) tags

/-- Trees not governed by shared reads are framed. These include absent
trees and the private mutable environment of a map callback. -/
def Outside (s : StateTb) (id : Nat) :=
  ∀ r total tree, ¬Live s.tbState id r total tree

def Origins (s u : StateTb) :=
  ∀ {aid r a tree}, findAllocation aid s.mem.allocations = some a →
    Live s.tbState aid r a.bytes.length tree → ∃ tree', Live u.tbState aid r a.bytes.length tree'

theorem Origins.same {s u : StateTb} (eq : u.tbState.allocTrees = s.tbState.allocTrees) :
    Origins s u := by
  intro aid r a tree _ src
  let ⟨segs,find,cover⟩ := src.2
  exact ⟨tree,src.1,segs,by rw [eq,find],cover⟩

structure Preserve (s u : StateTb) : Prop where
  tags : ∀ {aid t child}, Tag s aid t child → Tag u aid t child
  next : s.nextFrameId ≤ u.nextFrameId
  fresh : s.nextTag ≤ u.nextTag
  mem : u.mem = s.mem
  caller : u.callerMem = s.callerMem
  roots : u.allocRootTags = s.allocRootTags
  stored : u.memTags = s.memTags
  exposed : u.exposedTags = s.exposedTags
  untouched : ∀ id, Outside s id →
    miriFindAllocTree? id u.tbState.allocTrees = miriFindAllocTree? id s.tbState.allocTrees
  origins : Origins s u

structure Stable (s u : StateTb) : Prop extends Preserve s u where
  frames : u.tbState.frames = s.tbState.frames

variable {s u v : StateTb} {aid t id : Nat} {tail : List MiriFrameProtectors}

theorem Tag.plain (h : Tag s aid t true) : Tag s aid t := by
  let ⟨a, r, tree, find, live, ok, tag, bound, _⟩ := h
  exact ⟨a, r, tree, find, live, ok, tag, bound, fun bad => by cases bad⟩

theorem Preserve.refl (s : StateTb) : Preserve s s :=
  ⟨fun h => h, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
   fun _ _ => rfl, Origins.same rfl⟩

theorem Preserve.outside (p : Preserve s u) (h : Outside s aid) : Outside u aid := by
  intro r n tree live
  let ⟨segs,found,cover⟩ := live.2
  exact h r n tree ⟨live.1,segs,(p.untouched aid h).symm.trans found,cover⟩

theorem Preserve.missing (p : Preserve s u)
    (none : miriFindAllocTree? aid s.tbState.allocTrees = Option.none) :
    miriFindAllocTree? aid u.tbState.allocTrees = Option.none := by
  refine Eq.trans (p.untouched aid ?_) none
  intro r n tree live
  let ⟨_,found,_⟩ := live.2
  rw [none] at found
  cases found

theorem Outside.ne {r total : Nat} {tree : Tree} (h : Outside s id)
    (live : Live s.tbState aid r total tree) : id ≠ aid := by
  intro eq
  subst id
  exact h r total tree live

theorem Preserve.trans (a : Preserve s u) (b : Preserve u v) : Preserve s v :=
  ⟨fun h => b.tags (a.tags h), Nat.le_trans a.next b.next, Nat.le_trans a.fresh b.fresh,
   b.mem.trans a.mem, b.caller.trans a.caller, b.roots.trans a.roots,
   b.stored.trans a.stored, b.exposed.trans a.exposed,
   fun i h => (b.untouched i (a.outside h)).trans (a.untouched i h),
   fun found tree => by
     let ⟨_,mid⟩ := a.origins found tree
     exact b.origins (by rw [a.mem]; exact found) mid⟩

theorem Stable.refl (s : StateTb) : Stable s s := ⟨.refl s, rfl⟩

theorem Stable.trans (a : Stable s u) (b : Stable u v) : Stable s v :=
  ⟨a.toPreserve.trans b.toPreserve, b.frames.trans a.frames⟩

theorem Stable.top (h : Stable s u) (top : Top s id tail) : Top u id tail := by
  let ⟨tags, eq, lt, below, protect⟩ := top
  exact ⟨tags, h.frames.trans eq, Nat.lt_of_lt_of_le lt h.next, below,
    fun p hp => h.tags (protect p hp)⟩

theorem Top.below (h : Top s id tail) : Below s.nextFrameId s.tbState.frames := by
  let ⟨tags, eq, lt, older, _⟩ := h
  rw [eq]
  exact Every.cons lt (fun f hf => Nat.lt_trans (older f hf) lt)

theorem Top.restore (h : Top s id tail) (pres : Preserve s u)
    (frames : u.tbState.frames = s.tbState.frames) : Top u id tail :=
  Stable.top ⟨pres, frames⟩ h

end Anneal.MirWp.ReadState
