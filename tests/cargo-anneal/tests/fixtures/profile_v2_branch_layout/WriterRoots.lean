-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountRoots
import WriterHeap

namespace WriterRoots
open SharedHeap (Found)
open Trusted.MirAst Trusted.MirSemantics WriterTree WriterHeap

def singleton (root : Nat) : Path :=
  ⟨(· = root), (· = root), fun _ => False, root⟩

theorem root (id t n : Nat) :
    Good (singleton t) n (CountRoots.rootTree id t n) := by
  have nodes : SharedTree.Nodes (· = t) [⟨t, none, []⟩] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro u eq
      subst u
      refine ⟨⟨t, none, []⟩, ?_⟩
      simp only [miriFindTopoNode?, List.foldl, Nat.beq_refl, ite_true]
    · intro node mem
      rw [List.mem_singleton.mp mem]
      exact ⟨rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩
  refine ⟨{
    nodes := nodes
    tip := rfl
    separate := fun _ _ h => h
    known := fun _ h => h.elim (fun w => w) False.elim
    last := fun _ eq => Nat.le_of_eq eq
    parent := ?_
    child := ?_ }, ?_, ?_⟩
  · intro node mem
    rw [List.mem_singleton.mp mem]
    exact fun _ h => nomatch h
  · intro node mem
    rw [List.mem_singleton.mp mem]
    exact fun _ h => nomatch h
  · cases n with
    | zero => rfl
    | succ k => exact ⟨rfl, Nat.succ_pos k, Nat.zero_add _⟩
  · intro s mem
    cases n with
    | zero => cases mem
    | succ k =>
      rw [List.mem_singleton.mp mem]
      intro u eq
      change u = t at eq
      subst u
      refine ⟨⟨t, miriNewAccessed .unique .none⟩, ?_,
        fun _ => .inl rfl, fun h => nomatch h⟩
      simp only [miriFindTagEntry?, List.foldl, Nat.beq_refl, ite_true]

noncomputable def initial (cm : CallerMemory) : Heap :=
  ⟨(CountRoots.regs cm).tbState, 1, (CountRoots.regs cm).nextTag,
    fun i => singleton
      ((tbLookupRootTag i (CountRoots.regs cm).allocRootTags).getD 0)⟩

theorem valid (cm : CallerMemory) :
    Valid (entryMemoryWithCaller cm) (initial cm) := by
  have frames : (initial cm).tree.frames = [] :=
    (CountRoots.regs_preserves cm).1
  have registered (id n : Nat) (f : Found (entryMemoryWithCaller cm) id n) :
      ∃ t, (initial cm).path id = singleton t ∧ t < (initial cm).next ∧
        miriFindAllocTree? id (initial cm).tree.allocTrees =
          some (CountRoots.rootTree id t n) := by
    let ⟨a, found, _, len⟩ := f
    let ⟨t, lt, tag, tree⟩ := CountRoots.regs_root (cm := cm)
      ((CountRoots.miriFindAllocation_eq _ _).symm.trans found)
    subst n
    refine ⟨t, ?_, lt, tree⟩
    dsimp only [initial]
    rw [tag]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frames]
    intro _ mem
    cases mem
  · intro id n f u
    let ⟨t, path, lt, _⟩ := registered id n f
    rw [path]
    exact fun (eq : u = t) => eq.symm ▸ lt
  · intro id n f
    let ⟨t, path, _, tree⟩ := registered id n f
    rw [path]
    exact ⟨_, tree, rfl, root id t n⟩
  · intro id t lock
    rw [frames] at lock
    let ⟨_, mem, _⟩ := lock
    cases mem

private theorem init_lookup {tree : MiriTbState} {id : Nat}
    (missing : miriFindAllocTree? id tree.allocTrees = none) (i t n : Nat) :
    miriFindAllocTree? i (miriInitAllocTree tree id t n).allocTrees =
      if Nat.beq id i then some (CountRoots.rootTree id t n)
      else miriFindAllocTree? i tree.allocTrees := by
  simp only [miriInitAllocTree, miriUpsertAllocTree, missing]
  unfold miriFindAllocTree?
  exact SharedNodes.foldLast

private theorem missing_cons {id : Nat} {a : Allocation} {xs : List Allocation}
    (missing : findAllocation id (a :: xs) = none) :
    Nat.beq a.allocId id = false ∧ findAllocation id xs = none := by
  rw [findAllocation] at missing
  cases eq : Nat.beq a.allocId id <;> rw [eq] at missing
  · exact ⟨rfl, missing⟩
  · cases missing

private theorem register_fresh {id : Nat} (st : StateTb) (xs : List Allocation)
    (missing : findAllocation id xs = none)
    (free : miriFindAllocTree? id st.tbState.allocTrees = none) :
    miriFindAllocTree? id (tbRegisterMissingAllocs st xs).tbState.allocTrees =
      none := by
  induction xs generalizing st with
  | nil => exact free
  | cons a xs ih =>
    let ⟨ne, rest⟩ := missing_cons missing
    rw [tbRegisterMissingAllocs]
    cases newTree : miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some _ => exact ih st rest free
    | none =>
      refine ih _ rest ?_
      simp only [init_lookup newTree, ne]
      exact free

theorem fresh {cm : CallerMemory} {id : Nat}
    (none : findAllocation id cm.allocations = none) :
    Fresh (initial cm) id :=
  register_fresh (CountRoots.base cm) cm.allocations none rfl

def spill (x : Heap) (id n : Nat) : Heap :=
  { x with
    tree := miriInitAllocTree x.tree id x.next n
    path := x.set id (singleton x.next)
    next := x.next + 1 }

theorem fresh_spill {x : Heap} {id i n : Nat} (free : Fresh x id)
    (ne : id ≠ i) (other : Fresh x i) : Fresh (spill x id n) i := by
  unfold Fresh at free
  dsimp only [Fresh, spill]
  rw [init_lookup free, SharedBorrow.beq_false ne]
  exact other

private theorem append_lookup {xs : List Allocation} (a : Allocation)
    (missing : findAllocation a.allocId xs = none) (i : Nat) :
    miriFindAllocation i (xs ++ [a]) =
      if Nat.beq a.allocId i then some a else miriFindAllocation i xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    let ⟨head, rest⟩ := missing_cons missing
    rw [List.cons_append, miriFindAllocation, miriFindAllocation, ih rest]
    cases eq : Nat.beq a.allocId i with
    | false => rfl
    | true =>
      rw [← Nat.eq_of_beq_eq_true eq, head]
      rfl

theorem valid_spill {m m' : MemoryState} {x : Heap} {id n : Nat}
    {a : Allocation} (ok : Valid m x) (free : Fresh x id)
    (missing : findAllocation id m.allocations = none)
    (aid : a.allocId = id) (size : a.bytes.length = n)
    (added : m'.allocations = m.allocations ++ [a]) :
    Valid m' (spill x id n) := by
  have lookup (i : Nat) : miriFindAllocation i m'.allocations =
      if Nat.beq id i then some a else miriFindAllocation i m.allocations := by
    rw [added, ← aid]
    exact append_lookup a (aid.symm ▸ missing) i
  unfold Fresh at free
  have step (i k : Nat) (f : Found m' i k) :
      (∀ t, ((spill x id n).path i).seen t → t < x.next + 1) ∧
      Tracks i k ((spill x id n).path i) (spill x id n).tree := by
    let ⟨b, hit, live, len⟩ := f
    rw [lookup] at hit
    dsimp only [spill]
    cases eq : Nat.beq id i with
    | true =>
      rw [eq] at hit
      have ab : a = b := Option.some.inj hit
      have same := Nat.eq_of_beq_eq_true eq
      subst b
      subst i
      subst k
      rw [set_here, size]
      refine ⟨fun _ e => Nat.lt_succ_of_le (Nat.le_of_eq e), ?_⟩
      unfold Tracks
      rw [init_lookup free, Nat.beq_refl]
      exact ⟨_, rfl, rfl, root id x.next n⟩
    | false =>
      rw [eq] at hit
      have old : Found m i k := ⟨b, hit, live, len⟩
      rw [set_away _ _ (Nat.ne_of_beq_eq_false eq)]
      refine ⟨fun t h => Nat.lt_succ_of_lt (ok.bound i k old t h), ?_⟩
      unfold Tracks
      rw [init_lookup free, eq]
      exact ok.tracks i k old
  refine ⟨ok.frames, fun i k f => (step i k f).1,
    fun i k f => (step i k f).2, ?_⟩
  intro i t lock
  let ⟨⟨k, ⟨b, hit, live, len⟩⟩, tag⟩ := ok.locks i t lock
  have ne : id ≠ i := by
    intro same
    subst i
    rw [CountRoots.miriFindAllocation_eq, missing] at hit
    cases hit
  dsimp only [spill]
  rw [set_away _ _ ne]
  refine ⟨⟨k, b, ?_, live, len⟩, tag⟩
  rw [lookup, SharedBorrow.beq_false ne]
  exact hit

theorem valid_allocateStack {m : MemoryState} {x : Heap}
    (ok : Valid m x) (free : Fresh x m.nextAllocId)
    (missing : findAllocation m.nextAllocId m.allocations = none)
    (lay : LayoutData) :
    Valid (allocateStack m lay).1 (spill x m.nextAllocId lay.size) := by
  refine valid_spill ok free missing ?_ ?_ rfl
  · rfl
  · exact List.length_replicate

end WriterRoots
