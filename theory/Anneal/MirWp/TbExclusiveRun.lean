-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveRetag
public import Anneal.MirWp.TbPromoteFrame
public import Anneal.MirWp.TbReadFrames

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

variable {s u : StateTb} {aid r p q t : Nat} {tree : Tree} {a : Allocation}

abbrev branch (tree : Tree) (r p q : Nat) :=
  miriInsertChildTopo (miriInsertChildTopo tree r p) p q

def Owns (s : StateTb) (aid r : Nat) :=
  ∃ tree, Topology r tree ∧ (∀ i, Known tree i → i < s.nextTag) ∧
    Slot s.tbState aid tree (Rest r)

def Running (s : StateTb) (aid r p q : Nat) :=
  ∃ tree, Topology r tree ∧ ¬Known tree p ∧ ¬Known (miriInsertChildTopo tree r p) q ∧
    (∀ i, Known (branch tree r p q) i → i < s.nextTag) ∧
    Slot s.tbState aid (branch tree r p q) (Held r p q)

def Away (s u : StateTb) (aid : Nat) :=
  ∀ i, i ≠ aid →
    miriFindAllocTree? i u.tbState.allocTrees = miriFindAllocTree? i s.tbState.allocTrees

theorem Owns.keep (h : Owns s aid r) (fresh : s.nextTag ≤ u.nextTag)
    (same : miriFindAllocTree? aid u.tbState.allocTrees =
      miriFindAllocTree? aid s.tbState.allocTrees) : Owns u aid r := by
  let ⟨tr,top,small,rest⟩ := h
  exact ⟨tr,top,fun i k => Nat.lt_of_lt_of_le (small i k) fresh,rest.keep same⟩

private theorem unique_root {es : List MiriTagEntry} {F : Nat → Prop}
    (g : Group tree (Unique F) es) (entries : Entries r tree es)
    (tag : Known tree t) (onPath : F t) : t = r := by
  let ⟨loc,found,own⟩ := g.present tag
  let ⟨other,seen,safe⟩ := entries.present tag
  rw [found] at seen
  cases seen
  have perm : loc.perm = .unique := own onPath
  cases safe with
  | inl h =>
    have impossible : loc.perm = .frozen ∨ loc.perm = .cell := h.1
    rw [perm] at impossible
    cases impossible with
    | inl bad => cases bad
    | inr bad => cases bad
  | inr h => exact h.1

/-- A protected mutable slot has two distinct unique permissions.
It cannot be one of the frozen trees modified by shared read steps. -/
theorem Running.outside (h : Running s aid r p q) : Outside s aid := by
  intro root len tr live
  let ⟨base,_,_,other,_,es,got,g⟩ := h
  let ⟨_,segs,found,cover⟩ := live
  rw [got] at found
  cases found
  cases cover with
  | cons _ entries _ =>
    have first := unique_root g entries ((new_known base r p).old p q) (.inr (.inl rfl))
    have last := unique_root g entries (new_known _ p q) (.inl rfl)
    have eq := first.trans last.symm
    exact other (eq ▸ new_known base r p)

theorem Running.keep (h : Running s aid r p q) (pres : Preserve s u) :
    Running u aid r p q := by
  have eq := pres.untouched aid h.outside
  let ⟨base,top,fresh,other,bound,current⟩ := h
  exact ⟨base,top,fresh,other,fun i k => Nat.lt_of_lt_of_le (bound i k) pres.fresh,current.keep eq⟩

theorem Running.same (h : Running s aid r p q) (fresh : s.nextTag ≤ u.nextTag)
    (trees : u.tbState.allocTrees = s.tbState.allocTrees) : Running u aid r p q := by
  let ⟨base,top,new,other,bound,current⟩ := h
  exact ⟨base,top,new,other,fun i k => Nat.lt_of_lt_of_le (bound i k) fresh,
    current.keep (by rw [trees])⟩

theorem Running.read (h : Running s aid r p q)
    (only : miriProtectedTagsOnAlloc aid s.tbState.frames = [q]) :
    ∃ st, tbAccessMem s (some aid) (some q) 0 8 .read = .ok {s with tbState := st} ∧
      Running {s with tbState := st} aid r p q ∧ st.frames = s.tbState.frames ∧
      Away s {s with tbState := st} aid := by
  let ⟨tr,top,fresh,other,bound,current⟩ := h
  have tag := new_known (miriInsertChildTopo tr r p) p q
  let ⟨st,done,safe,frames⟩ := current.range (F := fun i => i = q ∨ i = p ∨ i = r)
    tag .read (fun _ g => g.perform
      ((top.child top.known fresh).child (new_known tr r p) other)
      tag (.inl rfl) (route_two top fresh other)
      (by rw [only]; exact free_one (fun _ => .inl rfl)) _ _ _ _)
  refine ⟨st,?_,⟨tr,top,fresh,other,bound,safe⟩,frames,?_⟩
  · dsimp only [tbAccessMem]
    rw [done]
  · intro i ne
    exact (miriPerformRangedAccess_preserves_other_alloc _ _ _ i _ _ _ _ _
      (no_beq (Ne.symm ne)) done).2

theorem Running.release (h : Running s aid r p q)
    (only : miriProtectedTagsOnAlloc aid s.tbState.frames = [q]) :
    ∃ st, miriReleaseOneProtector s.tbState aid q = .ok st ∧
      Running {s with tbState := st} aid r p q ∧ st.frames = s.tbState.frames ∧
      Away s {s with tbState := st} aid := by
  let ⟨tr,top,fresh,other,bound,current⟩ := h
  have path := (top.child top.known fresh).child (new_known tr r p) other
  let ⟨st,done,⟨es,get,g⟩,frames,away⟩ := current.release path (new_known _ p q)
    (.inl rfl) (route_two top fresh other)
    (by rw [only]; exact free_one (fun _ => .inl rfl))
  exact ⟨st,done,⟨tr,top,fresh,other,bound,es,get,g⟩,frames,away⟩

theorem Running.owns (h : Running s aid r p q) : Owns s aid r := by
  let ⟨tr,top,fresh,other,bound,es,get,g⟩ := h
  have path := (top.child top.known fresh).child (new_known tr r p) other
  refine ⟨_,path,bound,es,get,g.tags,?_⟩
  intro e mem root
  exact g.good e mem (.inr (.inr root))

theorem Owns.retire (h : Owns s aid r) (root : tbLookupRootTag aid s.allocRootTags = some r)
    (clear : miriProtectedTagsOnAlloc aid s.tbState.frames = [])
    (find : findAllocation aid s.mem.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut) (size : a.bytes.length = 8) :
    ∃ trees, deallocateLocalTb s (.indirect ⟨aid,0⟩) = .ok (retire s aid a trees) ∧
      ∀ i, i ≠ aid → miriFindAllocTree? i trees = miriFindAllocTree? i s.tbState.allocTrees := by
  let ⟨tr,top,_,es,got,g⟩ := h
  let ⟨loc,found,ok⟩ := g.present top.known
  have writable : Writable r tr es := ⟨g.tags,loc,found,ok rfl⟩
  refine retire_root top got ?_ root clear find live mutable
  rw [size]
  exact .cons (Nat.succ_pos 7) writable (.nil 8)

theorem owns_initial (s : StateTb) (lay : LayoutData) (size : lay.size = 8) :
    Owns (ReadState.reserve s lay) s.mem.nextAllocId s.nextTag := by
  refine ⟨_,.root,?_,[unique s.nextTag],?_,rfl,.cons (fun _ => rfl) .nil⟩
  · intro i h
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ mem => cases mem
  · change miriFindAllocTree? s.mem.nextAllocId
      (miriInitAllocTree s.tbState s.mem.nextAllocId s.nextTag lay.size).allocTrees = _
    rw [size]
    exact upsert_found (initialTree _ _ 8) _

end Exclusive
end Anneal.MirWp.ReadTree
