-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsArena

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec

/-- The remaining live spills form a suffix, dequeued in allocation order.
In this method storage-dead retires the accessor before frame exit
retires the two width arguments (if allocated). -/
structure Ledger (m : MemoryState) (pads : List Pad) (s : StateTb) : Prop where
  valid : Restored s.callerMem m
  mem : s.mem = layDown m pads
  roots : ∀ i, m.nextAllocId ≤ i → i < s.mem.nextAllocId → ∃ r, Rooted s i r
  clear : ∀ i, m.nextAllocId ≤ i → miriProtectedTagsOnAlloc i s.tbState.frames = []

namespace Ledger

variable {m : MemoryState} {pads : List Pad} {s u : StateTb} {x : Pad}

theorem fresh (h : Ledger m pads s) : Fresh s.mem := by
  rw [h.mem]
  exact Pad.fresh h.valid.2.1 _

theorem last (h : Ledger m pads s) : s.mem.nextAllocId = m.nextAllocId + pads.length := by
  rw [h.mem,Pad.next]

theorem keep (h : Ledger m pads s) (p : Preserve s u)
    (frames : u.tbState.frames = s.tbState.frames ∨ u.tbState.frames = []) :
    Ledger m pads u := by
  refine ⟨by rw [p.caller]; exact h.valid,p.mem.trans h.mem,?_,?_⟩
  · intro i lo hi
    rw [p.mem] at hi
    let ⟨r,root⟩ := h.roots i lo hi
    exact ⟨r,root.keep p⟩
  · intro i lo
    cases frames with
    | inl eq => rw [eq]; exact h.clear i lo
    | inr eq => rw [eq]; rfl

theorem stable (h : Ledger m pads s) (p : Stable s u) : Ledger m pads u :=
  h.keep p.toPreserve (.inl p.frames)

theorem packed {ty : MirTy} {v : Val} {t : TbTagVal}
    (h : Ledger m pads s) (size : x.bs.length = x.lay.size)
    (g : Grows s (Promotion.packed s x.lay ty v t x.bs)) :
    Ledger m (pads ++ [x]) (Promotion.packed s x.lay ty v t x.bs) := by
  refine ⟨h.valid,?_,?_,h.clear⟩
  · change extend s.mem x.lay x.bs true = _
    rw [h.mem,Pad.snoc]
  · intro i lo hi
    have bound : i ≤ s.mem.nextAllocId := Nat.le_of_lt_succ hi
    cases Nat.eq_or_lt_of_le bound with
    | inl eq =>
      rw [eq]
      exact ⟨s.nextTag,packed_root (unused h.fresh) size⟩
    | inr lt =>
      let ⟨r,root⟩ := h.roots i lo lt
      exact ⟨r,g.roots root⟩

abbrev after (m : MemoryState) (x : Pad) := extend m x.lay x.bs false
abbrev resident (id : Nat) := LocalSlot.indirect ⟨id,0⟩

theorem release (h : Ledger m (x :: pads) s) :
    ∃ u, deallocateLocalTb s (resident m.nextAllocId) = .ok u ∧
      Ledger (after m x) pads u ∧ u.callerMem = s.callerMem ∧
      u.tbState.frames = s.tbState.frames ∧ s.nextFrameId = u.nextFrameId ∧
      ∀ a, Grows a s → findAllocation m.nextAllocId a.mem.allocations = none → Grows a u := by
  let id := m.nextAllocId
  let a := stackAlloc m x.lay x.bs true
  have found : findAllocation id s.mem.allocations = some a := by
    rw [h.mem]; exact Pad.first h.valid.2.1 _ _
  have lt : m.nextAllocId < s.mem.nextAllocId := by
    rw [h.last]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  let ⟨r,root⟩ := h.roots id (Nat.le_refl _) lt
  let ⟨trees,done,others⟩ := release_stack root.tag root.root root.fresh
    (h.clear _ (Nat.le_refl _)) found rfl
  let u := retire s id a trees
  refine ⟨u,done,⟨h.valid.extend_dead x.lay x.bs,?_,?_,?_⟩,rfl,rfl,rfl,
    fun _ g absent => g.retire absent found others⟩
  · change {s.mem with allocations := replaceAllocation (stackAlloc m x.lay x.bs false) s.mem.allocations} = _
    rw [h.mem]
    exact Pad.retireFirst h.valid.2.1 x pads
  · intro i lo hi
    have later : id < i := lo
    let ⟨j,rt⟩ := h.roots i (Nat.le_of_lt later) hi
    exact ⟨j,rt.frame (FrameFor.retire found others (Nat.ne_of_gt later))⟩
  · exact fun i lo => h.clear i (Nat.le_of_lt lo)

end Ledger
end Insert
