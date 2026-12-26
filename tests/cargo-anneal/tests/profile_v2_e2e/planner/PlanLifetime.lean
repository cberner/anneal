-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSlot

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

variable {s t u v : StateTb} {m : MemoryState} {f : Frame}

noncomputable abbrev one (f : Frame) (m : MemoryState) (alive : Bool) :=
  extend m layout f.encoded alive

noncomputable abbrev two (f : Frame) (m : MemoryState) (left right : Bool) :=
  f.one (f.one m left) right

theorem nextFresh (s : StateTb) (f : Frame) (fresh : Fresh s.mem)
    (h : Stable (f.save s) u) : Fresh u.mem := by
  rw [h.mem]
  exact fresh_extend fresh layout f.encoded true

/-- Keep the two independent root loans until the callee frame exits. -/
structure PairLive (f : Frame) (s v : StateTb) : Prop where
  grow : Grows s v
  mem : v.mem = f.two s.mem true true
  next : s.nextFrameId ≤ v.nextFrameId
  frames : v.tbState.frames = s.tbState.frames
  caller : v.callerMem = s.callerMem
  left : ∃ r, Rooted v s.mem.nextAllocId r
  right : ∃ r, Rooted v (s.mem.nextAllocId + 1) r

theorem pair_live (fresh : Fresh s.mem) (left : Stable (f.save s) u)
    (right : Stable (f.save u) v) : PairLive f s v := by
  have fresh' := nextFresh s f fresh left
  have e : u.mem = f.one s.mem true := left.mem
  let prev := (f.growth fresh).trans (Grows.ofPreserve left.toPreserve)
  let post := (f.growth fresh').trans (Grows.ofPreserve right.toPreserve)
  refine ⟨prev.trans post,?_,Nat.le_trans left.next right.next,right.frames.trans left.frames,
    right.caller.trans left.caller,⟨s.nextTag,post.roots ((f.origin fresh).keep left.toPreserve)⟩,
    ⟨u.nextTag,?_⟩⟩
  · rw [right.mem]
    change f.one u.mem true = _
    rw [e]
  · have root := (f.origin fresh').keep right.toPreserve
    rw [e] at root
    exact root

theorem PairLive.top {idx : Nat} {tail : List MiriFrameProtectors}
    (h : PairLive f s v) (top : Top s idx tail) : Top v idx tail := by
  let ⟨tags,eq,lt,below,protect⟩ := top
  exact ⟨tags,h.frames.trans eq,Nat.lt_of_lt_of_le lt h.next,below,
    fun p hp => h.grow.tags (protect p hp)⟩

theorem PairLive.keep (h : PairLive f s v) (p : Preserve v u) (eq : u.tbState.frames = t.tbState.frames)
    (base : Preserve t s) : PairLive f t u := by
  have same := base.mem.symm
  let ⟨r,root⟩ := h.left
  let ⟨q,child⟩ := h.right
  refine ⟨((Grows.ofPreserve base).trans h.grow).trans (Grows.ofPreserve p),?_,
    Nat.le_trans base.next (Nat.le_trans h.next p.next),eq,
    p.caller.trans (h.caller.trans base.caller),⟨r,?_⟩,⟨q,?_⟩⟩
  · rw [same,p.mem,h.mem]
  · rw [same]
    exact root.keep p
  · rw [same]
    exact child.keep p

theorem retire_first {trees : List MiriAllocTree} (f : Frame) (fresh : Fresh m)
    (mem : s.mem = f.two m true true) :
    (retire s m.nextAllocId (stackAlloc m layout f.encoded true) trees).mem =
      f.two m false true := by
  have same : Nat.beq (stackAlloc m layout f.encoded true).allocId m.nextAllocId = true :=
    nat_beq_refl _
  have replace : ∀ tail : List Allocation,
      replaceAllocation (stackAlloc m layout f.encoded false)
        ((f.one m true).allocations ++ tail) = (f.one m false).allocations ++ tail := by
    intro tail
    change replaceAllocation (stackAlloc m layout f.encoded false)
      (m.allocations ++ [stackAlloc m layout f.encoded true] ++ tail) =
        m.allocations ++ [stackAlloc m layout f.encoded false] ++ tail
    rw [List.append_assoc,List.append_assoc,
      replaceAllocation_append_of_lt (a' := stackAlloc m layout f.encoded false) fresh]
    exact congrArg (m.allocations ++ ·) (replaceAllocation_cons_eq same)
  change {s.mem with allocations := replaceAllocation (stackAlloc m layout f.encoded false) s.mem.allocations} = _
  rw [mem]
  exact congrArg (fun allocs => MemoryState.mk (m.nextAllocId+1+1) allocs m.exposedAllocs)
    (replace [stackAlloc (f.one m true) layout f.encoded true])

theorem retire_second {trees : List MiriAllocTree} (f : Frame) (fresh : Fresh m)
    (mem : s.mem = f.one m true) :
    (retire s m.nextAllocId (stackAlloc m layout f.encoded true) trees).mem = f.one m false := by
  change {s.mem with allocations := replaceAllocation (stackAlloc m layout f.encoded false) s.mem.allocations} = _
  rw [mem]
  unfold one
  rw [replace_extend fresh]
  rfl

end Frame
end Removals.Plan
