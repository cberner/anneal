-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterRules
import CountRoots
import Anneal.MirSymExec.V2.MemLawsBytes

namespace WriterRetire
open SharedHeap (Found)
open Trusted.MirAst Trusted.MirSemantics WriterHeap TbTrace Anneal.MirWp
open Anneal.MirSymExec.V2 (findAllocation_replaceAllocation_same
  findAllocation_replaceAllocation_ne)

variable {m : MemoryState} {s : StateTb} {x : Heap} {a : Allocation}
  {id t j : Nat}

-- Stack deallocation leaves the allocation in the list. The first lookup
-- of its ID must still find this entry, now marked dead.
noncomputable abbrev deadMem (m : MemoryState) (a : Allocation) : MemoryState :=
  {m with allocations := replaceAllocation {a with live := false} m.allocations}

theorem lookup_here (lookup : findAllocation id m.allocations = some a) :
    findAllocation id (deadMem m a).allocations =
      some {a with live := false} := by
  have eq := findAllocation_allocId_eq lookup
  subst id
  exact findAllocation_replaceAllocation_same _ a {a with live := false} lookup

theorem lookup_away (lookup : findAllocation id m.allocations = some a)
    (ne : id ≠ j) :
    findAllocation j (deadMem m a).allocations =
      findAllocation j m.allocations :=
  findAllocation_replaceAllocation_ne j {a with live := false}
    (fun eq => ne ((findAllocation_allocId_eq lookup).symm.trans eq)) _

private theorem valid_dead (valid : Valid m x)
    (lookup : findAllocation id m.allocations = some a)
    (free : ∀ u, ¬ Protects x.tree.frames id u) : Valid (deadMem m a) x := by
  have away (i n : Nat) (ne : id ≠ i) :
      Found (deadMem m a) i n ↔ Found m i n := by
    unfold Found
    rw [CountRoots.miriFindAllocation_eq, lookup_away lookup ne,
      CountRoots.miriFindAllocation_eq]
  have prior (i n : Nat) (found : Found (deadMem m a) i n) : Found m i n := by
    cases Decidable.em (id = i) with
    | inr ne => exact (away i n ne).mp found
    | inl eq =>
      subst i
      let ⟨b, hit, live, _⟩ := found
      rw [CountRoots.miriFindAllocation_eq, lookup_here lookup] at hit
      cases hit
      cases live
  refine ⟨valid.frames, fun i n f => valid.bound i n (prior i n f),
    fun i n f => valid.tracks i n (prior i n f), ?_⟩
  intro i u lock
  let ⟨⟨n, found⟩, tag⟩ := valid.locks i u lock
  have ne : id ≠ i := fun eq => free u (eq.symm ▸ lock)
  exact ⟨⟨n, (away i n ne).mpr found⟩, tag⟩

private theorem no_protectors {fs : List MiriFrameProtectors}
    (free : ∀ u, ¬ Protects fs id u) : miriProtectedTagsOnAlloc id fs = [] := by
  unfold miriProtectedTagsOnAlloc
  refine List.foldlRecOn (motive := fun ts : List Nat => ts = []) fs _ rfl ?_
  intro _ ih f hf
  refine List.foldlRecOn (motive := fun ts : List Nat => ts = [])
    f.protectedTags _ ih ?_
  intro _ keep pair hp
  cases eq : Nat.beq pair.1 id with
  | false => exact keep
  | true =>
    apply False.elim
    apply free pair.2
    refine ⟨f, hf, ?_⟩
    rw [← Nat.eq_of_beq_eq_true eq]
    exact hp

-- The interpreter checks protectors again after the write. No segment
-- can have an accessed protected entry when the allocation has no locks.
private theorem clear_tags {s' : StateTb} {size : Nat} {tree : MiriAllocTree}
    (access : tbAccessMem s (some id) (some t) 0 size .write = .ok s')
    (hit : miriFindAllocTree? id s'.tbState.allocTrees = some tree)
    (free : ∀ u, ¬ Protects s'.tbState.frames id u) :
    tbDeallocationAccess s id (some t) size =
      .ok {s' with memTags := tbClearAllocTags id s'.memTags} := by
  rw [tbDeallocationAccess, access]
  dsimp only
  rw [hit]
  dsimp only
  rw [no_protectors free, ite_bool_false]
  have noneActive {α : Type} {xs : List α} {p : α → Bool}
      (no : ∀ e, p e = false) : xs.any p = false := by
    induction xs with
    | nil => rfl
    | cons e _ ih => rw [List.any_cons, no e, ih]; rfl
  apply noneActive
  intro seg
  apply noneActive
  intro entry
  rw [List.any_nil, Bool.and_false, Bool.false_and]

-- The root write may invalidate aliases created by the expression that
-- borrowed the temporary. Only the ghost path is trimmed before the write.
theorem deallocate (valid : Valid s.mem x)
    (lookup : findAllocation id s.mem.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (writer : (x.path id).writer t) (free : ∀ u, ¬ Protects x.tree.frames id u)
    (root : tbLookupRootTag id s.allocRootTags = some t) :
    ∃ y, deallocateLocalTb (x.apply s) (.indirect ⟨id, 0⟩) =
        .ok (y.apply {s with
          mem := deadMem s.mem a, memTags := tbClearAllocTags id s.memTags}) ∧
      Valid (deadMem s.mem a) y ∧ Preserves (x.trim id t) y ∧
      y.frame = x.frame ∧ y.next = x.next ∧
      SharedTree.Same id x.tree y.tree := by
  have found : Found s.mem id a.bytes.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq _ _).trans lookup, live, rfl⟩
  have exclusive : Exclusive x id t :=
    ⟨writer, fun u lock => False.elim (free u lock)⟩
  let ⟨y, access, ok, kept⟩ := write (s := s) (off := 0) (len := a.bytes.length)
    rules valid found exclusive (Nat.le_of_eq (Nat.zero_add _))
  have unlocked : ∀ u, ¬ Protects y.tree.frames id u := by
    rw [kept.stack]
    exact free
  let ⟨_, frame, next, _⟩ := tbAccessMem_preserves_non_tb _ _ _ _ _ _ _ access
  refine ⟨y, ?_, valid_dead ok lookup unlocked, kept, frame, next, ?_⟩
  · let ⟨tree, hit, _⟩ := ok.tracks id _ found
    have checked := clear_tags access hit unlocked
    have stack : deallocateStack s.mem ⟨id, 0⟩ = .ok (deadMem s.mem a) := by
      simp only [deallocateStack, deadMem, Nat.beq_refl, Bool.not_true,
        ite_bool_false (b := false) rfl, lookup, live, mutable]
    have look : findAllocation id (x.apply s).mem.allocations = some a := lookup
    have tag : tbLookupRootTag id (x.apply s).allocRootTags = some t := root
    simp only [deallocateLocalTb, look, tag, checked]
    dsimp only [Heap.apply]
    rw [stack]
  · intro i ne
    exact (tbAccessMem_preserves_other_alloc _ _ _ _ _ _ _ _
      (SharedBorrow.beq_false (Ne.symm ne)) access).2

theorem storageDead {p : Program} {mi : TbProgramMeta}
    {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
    {b : Body} {bb : BasicBlock} {i : Nat} {xs : Slots} {ts : TbTrace.Tags}
    (same : x.apply s = s) (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.storageDead i))
    (nonzero : Nat.beq i 0 = false)
    (slot : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (.indirect ⟨id, 0⟩))
    (locals : Trusted.MirSemantics.setElem? f.frame.locals i .dead = some xs)
    (tags : Trusted.MirSemantics.setElem? f.localTags i .none = some ts)
    (valid : Valid s.mem x)
    (lookup : findAllocation id s.mem.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (writer : (x.path id).writer t) (free : ∀ u, ¬ Protects x.tree.frames id u)
    (root : tbLookupRootTag id s.allocRootTags = some t)
    (next : ∀ y, Valid (deadMem s.mem a) y → Preserves (x.trim id t) y →
      y.frame = x.frame → y.next = x.next → SharedTree.Same id x.tree y.tree →
      Runs p mi post (advance f rest (y.apply {s with
        mem := deadMem s.mem a, memTags := tbClearAllocTags id s.memTags})
        xs ts)) :
    Runs p mi post s := by
  let ⟨y, step, ok, kept, frame, fresh, other⟩ :=
    deallocate valid lookup live mutable writer free root
  rw [same] at step
  refine .step ?_ (next y ok kept frame fresh other)
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, nonzero, ite_bool_false (b := false) rfl, slot, locals,
    tags, step]
  rfl

end WriterRetire
