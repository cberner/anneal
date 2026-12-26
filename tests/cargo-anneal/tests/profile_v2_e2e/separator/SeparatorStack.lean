-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorBase
import WidthSlot
import Init.Data.List.Lemmas

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.MirSymExec.V2.ProgramExec
  (Fresh Restored extend stackAlloc find_extend fresh_extend)
open Search.Spill.Slot (unused)

-- At most three nested spills are live per comparison. The pair outlives
-- the predicate's two locals. Retiring one appends its dead allocation to
-- the earlier snapshot, even when later locals have already been retired.
structure Scope (s u : StateTb) : Prop where
  grow : Grows s u
  next : s.nextFrameId ≤ u.nextFrameId
  caller : u.callerMem = s.callerMem
  alloc : s.mem.nextAllocId ≤ u.mem.nextAllocId
  freed : ∃ extra, u.mem.allocations = s.mem.allocations ++ extra ∧
    (∀ c f, calleeLiveAllocations c f extra = []) ∧
    ∀ a, a ∈ extra → a.allocId < u.mem.nextAllocId

variable {s u z : StateTb} {l : LayoutData} {bs : List AllocByte}

theorem Scope.keep (h : Preserve s u) : Scope s u := by
  refine ⟨.ofPreserve h, h.next, h.caller, ?_, [], ?_, fun _ _ => rfl,
    fun _ ha => by cases ha⟩
  · rw [h.mem]; exact Nat.le_refl _
  · rw [h.mem, List.append_nil]

theorem Scope.trans (h : Scope s u) (k : Scope u z) : Scope s z := by
  let ⟨xs, hx, dead, small⟩ := h.freed
  let ⟨ys, hy, gone, fit⟩ := k.freed
  refine ⟨h.grow.trans k.grow, Nat.le_trans h.next k.next, k.caller.trans h.caller,
    Nat.le_trans h.alloc k.alloc, xs ++ ys, ?_, ?_, ?_⟩
  · rw [hy, hx, List.append_assoc]
  · intro c f
    rw [calleeLiveAllocations_append, dead, gone]
    rfl
  · intro a ha
    cases List.mem_append.mp ha with
    | inl hx' => exact Nat.lt_of_lt_of_le (small _ hx') k.alloc
    | inr hy' => exact fit _ hy'

theorem Scope.advance (h : Scope s u) : Advance s u := by
  refine ⟨h.grow, h.next, h.caller, h.alloc, ?_⟩
  intro cm restored
  let ⟨xs, hx, dead, small⟩ := h.freed
  let ⟨ok, fresh, prev, he, gone⟩ := restored
  refine ⟨ok, ?_, prev ++ xs, ?_, ?_⟩
  · intro a ha
    rw [hx] at ha
    cases List.mem_append.mp ha with
    | inl hp => exact Nat.lt_of_lt_of_le (fresh _ hp) h.alloc
    | inr hs => exact small _ hs
  · rw [hx, he, List.append_assoc]
  · intro c f
    rw [calleeLiveAllocations_append, gone, dead]
    rfl

-- A single fresh stack allocation, possibly followed by shared loans.
-- Its original root is needed for deallocation after reborrowing.
structure Saved (s u : StateTb) (l : LayoutData) (bs : List AllocByte) : Prop where
  fresh : Fresh s.mem
  grow : Grows s u
  next : s.nextFrameId ≤ u.nextFrameId
  caller : u.callerMem = s.callerMem
  mem : u.mem = extend s.mem l bs true
  root : Rooted u s.mem.nextAllocId s.nextTag

theorem Saved.pack {ty : MirTy} {v : Val} {t : TbTagVal}
    (fresh : Fresh s.mem) (size : bs.length = l.size)
    (grow : Grows s (Promotion.packed s l ty v t bs)) :
    Saved s (Promotion.packed s l ty v t bs) l bs :=
  ⟨fresh, grow, Nat.le_refl _, rfl, rfl, packed_root (unused fresh) size⟩

theorem Saved.keep (h : Saved s u l bs) (k : Preserve u z) : Saved s z l bs :=
  ⟨h.fresh, h.grow.trans (.ofPreserve k), Nat.le_trans h.next k.next,
    k.caller.trans h.caller, k.mem.trans h.mem, h.root.keep k⟩

theorem Saved.available (h : Saved s u l bs) : Fresh u.mem := by
  rw [h.mem]
  exact fresh_extend h.fresh _ _ _

theorem Saved.pop (h : Saved s u l bs) (k : Scope u z)
    (clear : miriProtectedTagsOnAlloc s.mem.nextAllocId z.tbState.frames = []) :
    ∃ w, deallocateLocalTb z (.indirect ⟨s.mem.nextAllocId, 0⟩) = .ok w ∧
      Scope s w ∧ w.tbState.frames = z.tbState.frames := by
  let a := stackAlloc s.mem l bs true
  let gone := stackAlloc s.mem l bs false
  have found : findAllocation s.mem.nextAllocId z.mem.allocations = some a := by
    apply k.grow.find
    rw [h.mem]
    exact find_extend h.fresh _ _ _
  have origin := k.grow.roots h.root
  let ⟨trees, release, other⟩ :=
    release_stack origin.tag origin.root origin.fresh clear found rfl
  let w := retire z s.mem.nextAllocId a trees
  have id : u.mem.nextAllocId = s.mem.nextAllocId + 1 :=
    congrArg MemoryState.nextAllocId h.mem
  have lt : s.mem.nextAllocId < z.mem.nextAllocId := by
    have he := k.alloc
    rw [id] at he
    exact he
  let ⟨xs, hx, dead, small⟩ := k.freed
  refine ⟨w, release, ⟨(h.grow.trans k.grow).retire (unused h.fresh) found other,
    Nat.le_trans h.next k.next, k.caller.trans h.caller, Nat.le_of_lt lt,
    gone :: xs, ?_, ?_, ?_⟩, rfl⟩
  · change replaceAllocation gone z.mem.allocations = _
    rw [hx, h.mem]
    change replaceAllocation gone (s.mem.allocations ++ [a] ++ xs) = _
    rw [List.append_assoc, replaceAllocation_append_of_lt (a' := gone) h.fresh]
    exact congrArg (s.mem.allocations ++ ·)
      (replaceAllocation_cons_eq (x := a) (a' := gone) (nat_beq_refl _))
  · intro c f
    rw [calleeLiveAllocations_cons_dead (a := gone) rfl]
    exact dead c f
  · intro x hx'
    cases hx' with
    | head => exact lt
    | tail _ ht => exact small _ ht

-- StorageDead may retire a promoted local. The change to the stack is
-- separate from the memory action supplied by Saved.pop.
theorem storageDead {k : Link} {id b i j : Nat} {body : Body} {bb : BasicBlock}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {pos : MemPlace}
    (hb : get prog.bodies id = some body) (block : get body.basicBlocks b = some bb)
    (pc : get bb.statements i = some (.storageDead j)) (nz : Nat.beq j 0 = false)
    (tm : lookupBodyTbMeta id body.tbMeta ({} : TbProgramMeta).bodyMeta = {})
    (slot : get ls j = some (.indirect pos)) (wr : set ls j dead = some ls')
    (tags : set ts j .none = some ts')
    (run : deallocateLocalTb (k.atPc s id b i ls ts) (.indirect pos) = .ok u) :
    Steps prog (k.atPc s id b i ls ts) (k.atPc u id b (i+1) ls' ts') := by
  refine Steps.one (statement hb block pc tm ?_)
  unfold Anneal.MirWp.Borrowed.get at slot
  unfold Anneal.MirWp.Borrowed.set at wr tags
  dsimp only [evalStatementTb, Link.frame, FrameTb.mk]
  rw [nz, slot]
  dsimp only
  rw [wr, tags, run]
  rfl

end Separator
