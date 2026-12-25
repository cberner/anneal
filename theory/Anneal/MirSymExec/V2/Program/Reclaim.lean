-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Stack

public section

/-!
# Returning over stack allocations

A call may leave dead allocations and a larger next allocation ID. Give
the caller the resulting memory, with a certificate that future IDs are
fresh and that caller-visible memory and live allocations are unchanged.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] def Restored (cm : CallerMemory) (m : MemoryState) : Prop :=
  validCallerMemory cm = true ∧ Fresh m ∧
    ∃ xs, m.allocations = cm.allocations ++ xs ∧
      ∀ c f, calleeLiveAllocations c f xs = []

theorem restored_entry {cm : CallerMemory} (hc : validCallerMemory cm = true) :
    Restored cm (entryMemoryWithCaller cm) :=
  ⟨hc, fresh_entry cm, [], (List.append_nil _).symm, fun _ _ => rfl⟩

theorem Restored.extend_dead {cm : CallerMemory} {m : MemoryState}
    (h : Restored cm m) (l : LayoutData) (bs : List AllocByte) :
    Restored cm (extend m l bs false) := by
  let ⟨xs, he, hx⟩ := h.2.2
  refine ⟨h.1, fresh_extend h.2.1 _ _ _, xs ++ [stackAlloc m l bs false],
    ?_, ?_⟩
  · exact (congrArg (· ++ [stackAlloc m l bs false]) he).trans
      (List.append_assoc _ _ _)
  · intro c f
    rw [calleeLiveAllocations_append, hx, List.nil_append,
      calleeLiveAllocations_cons_dead (a := stackAlloc m l bs false) rfl]
    rfl

theorem Restored.extract {cm : CallerMemory} {m : MemoryState}
    (h : Restored cm m) (ls : List LocalSlot) :
    extractReturnMemoryV2 cm m ls = cm := by
  cases m with
  | mk n allocs exp =>
    let ⟨xs, he, hx⟩ := h.2.2
    change allocs = cm.allocations ++ xs at he
    cases he
    rw [extractReturnMemoryV2_append h.1, hx, List.append_nil]

theorem extract_spills {cm : CallerMemory} {m : MemoryState}
    (h : Restored cm m) (ls : List LocalSlot) (ys : List Allocation)
    (n : Nat) (exp : List (AllocId × Mutability))
    (hy : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds ls) ys = []) :
    extractReturnMemoryV2 cm ⟨n, m.allocations ++ ys, exp⟩ ls = cm := by
  let ⟨xs, he, hx⟩ := h.2.2
  rw [he, List.append_assoc, extractReturnMemoryV2_append h.1,
    calleeLiveAllocations_append, hx, hy, List.nil_append, List.append_nil]

theorem extract_abort {cm : CallerMemory} {m : MemoryState}
    (h : Restored cm m) (ys : List Allocation)
    (n : Nat) (exp : List (AllocId × Mutability)) :
    extractCallerMemory cm ⟨n, m.allocations ++ ys, exp⟩ = cm := by
  let ⟨xs, he, _⟩ := h.2.2
  rw [he, List.append_assoc, extractCallerMemory_append _ h.1]

@[expose] def places : List LocalSlot → List MemPlace
  | [] => []
  | .indirect mp :: rest => mp :: places rest
  | _ :: rest => places rest

@[expose] noncomputable def release (m : MemoryState) :
    List MemPlace → Except FaultKind MemoryState
  | [] => .ok m
  | mp :: ps =>
    match deallocateStack m mp with
    | .error k => .error k
    | .ok m₁ => release m₁ ps

theorem release_frame (m : MemoryState) (ls : List LocalSlot) :
    deallocateFrameLocalsV2 m ls = release m (places ls) := by
  induction ls generalizing m with
  | nil => rfl
  | cons sl ls ih =>
    cases sl with
    | indirect mp =>
      dsimp only [deallocateFrameLocalsV2, deallocateLocal, places, release]
      cases deallocateStack m mp with
      | error _ => rfl
      | ok m' => exact ih m'
    | _ => exact ih m

theorem release_first {m : MemoryState} (hf : Fresh m)
    (l : LayoutData) (bs : List AllocByte)
    (tail : List Allocation) (n : Nat) (exp : List (AllocId × Mutability)) :
    deallocateStack ⟨n, (extend m l bs true).allocations ++ tail, exp⟩
        (address m) =
      .ok ⟨n, (extend m l bs false).allocations ++ tail, exp⟩ := by
  have ha : Nat.beq (stackAlloc m l bs true).allocId m.nextAllocId = true :=
    Nat.beq_refl _
  have hw : replaceAllocation (stackAlloc m l bs false)
      ((extend m l bs true).allocations ++ tail) =
      (extend m l bs false).allocations ++ tail := by
    change replaceAllocation (stackAlloc m l bs false)
      (m.allocations ++ [stackAlloc m l bs true] ++ tail) =
        m.allocations ++ [stackAlloc m l bs false] ++ tail
    rw [List.append_assoc, List.append_assoc,
      replaceAllocation_append_of_lt (a' := stackAlloc m l bs false) hf]
    exact congrArg (m.allocations ++ ·) (replaceAllocation_cons_eq ha)
  unfold deallocateStack
  dsimp only
  rw [ite_bool_false (b := !Nat.beq (address m).offset 0) rfl,
    show (address m).allocId = m.nextAllocId from rfl,
    findAllocation_append_left (find_extend hf l bs true)]
  dsimp only
  rw [ite_bool_false (b := !(stackAlloc m l bs true).live) rfl]
  exact congrArg (fun xs => Except.ok (MemoryState.mk n xs exp)) hw

theorem release_pair {m : MemoryState} (hf : Fresh m)
    (l₁ l₂ : LayoutData) (bs₁ bs₂ : List AllocByte) :
    let m₁ := extend m l₁ bs₁ true
    release (extend m₁ l₂ bs₂ true) [address m, address m₁] =
      .ok (extend (extend m l₁ bs₁ false) l₂ bs₂ false) := by
  let m₁ := extend m l₁ bs₁ true
  let m₁' := extend m l₁ bs₁ false
  have h : deallocateStack (extend m₁ l₂ bs₂ true) (address m) =
      .ok (extend m₁' l₂ bs₂ true) :=
    release_first hf l₁ bs₁ [stackAlloc m₁ l₂ bs₂ true]
      (m₁.nextAllocId + 1) m₁.exposedAllocs
  dsimp only [release]
  rw [h]
  change (match deallocateStack (extend m₁' l₂ bs₂ true) (address m₁') with
    | .error k => Except.error k
    | .ok m' => Except.ok m') = _
  rw [deallocate_extend (fresh_extend hf _ _ _)]

theorem extract_pair {cm : CallerMemory} {m : MemoryState}
    {ls : List LocalSlot} (h : Restored cm m)
    (l₁ l₂ : LayoutData) (bs₁ bs₂ : List AllocByte)
    (hs : frameLocalAllocIds ls = [m.nextAllocId, m.nextAllocId + 1]) :
    extractReturnMemoryV2 cm (extend (extend m l₁ bs₁ true) l₂ bs₂ true) ls =
      cm := by
  let m₁ := extend m l₁ bs₁ true
  let a := stackAlloc m l₁ bs₁ true
  let b := stackAlloc m₁ l₂ bs₂ true
  have ha : natNotElem a.allocId (frameLocalAllocIds ls) = false := by
    rw [hs]
    change (!Nat.beq m.nextAllocId m.nextAllocId && _) = false
    rw [Nat.beq_refl]
    rfl
  have hb : natNotElem b.allocId (frameLocalAllocIds ls) = false := by
    rw [hs]
    change (_ && (!Nat.beq (m.nextAllocId + 1) (m.nextAllocId + 1) && true)) =
      false
    rw [Nat.beq_refl]
    exact Bool.and_false _
  change extractReturnMemoryV2 cm
    ⟨m₁.nextAllocId + 1, m.allocations ++ [a] ++ [b], m.exposedAllocs⟩ ls = cm
  rw [List.append_assoc]
  apply extract_spills h
  rw [List.cons_append, List.nil_append, calleeLiveAllocations_cons_frame ha,
    calleeLiveAllocations_cons_frame hb]
  rfl

/-- A spill prefix must stay fresh and leave the caller's allocations
unchanged, including on an abort before subsequent spills. -/
structure SpillPrefix (cm : CallerMemory) (m : MemoryState) : Prop where
  fresh : Fresh m
  extract : ∀ ys n exp, extractCallerMemory cm
    ⟨n, m.allocations ++ ys, exp⟩ = cm

theorem Restored.prefix {cm : CallerMemory} {m : MemoryState}
    (h : Restored cm m) : SpillPrefix cm m :=
  ⟨h.2.1, extract_abort h⟩

theorem SpillPrefix.push {cm : CallerMemory} {m : MemoryState}
    (h : SpillPrefix cm m) (ty : MirTy) (v : Val) (l : LayoutData) :
    SpillPrefix cm (spill m ty v l) := by
  refine ⟨fresh_extend h.fresh _ _ _, ?_⟩
  intro ys n exp
  dsimp only [spill, extend]
  rw [List.append_assoc, h.extract]

theorem SpillPrefix.abort {cm : CallerMemory} {m : MemoryState}
    (h : SpillPrefix cm m) : extractCallerMemory cm m = cm := by
  have he := h.extract [] m.nextAllocId m.exposedAllocs
  rw [List.append_nil] at he
  exact he

/-- Returning at the root extracts the caller's memory. A nested return
also frees stack slots and must restore the input to the continuation. -/
structure Cleanup (cm : CallerMemory) (m m' : MemoryState)
    (ls : List LocalSlot) : Prop where
  extract : extractReturnMemoryV2 cm m ls = cm
  release : deallocateFrameLocalsV2 m ls = .ok m'
  restored : Restored cm m'

theorem cleanup_now {cm : CallerMemory} {m : MemoryState}
    {ls : List LocalSlot} (h : Restored cm m)
    (hd : deallocateFrameLocalsV2 m ls = .ok m) :
    Cleanup cm m m ls :=
  ⟨h.extract _, hd, h⟩

theorem cleanup_one {cm : CallerMemory} {m : MemoryState}
    {l : LayoutData} {bs : List AllocByte} {ls : List LocalSlot}
    (h : Restored cm m)
    (hi : frameLocalAllocIds ls = [m.nextAllocId])
    (hp : places ls = [address m]) :
    Cleanup cm (extend m l bs true) (extend m l bs false) ls := by
  refine ⟨?_, ?_, h.extend_dead _ _⟩
  · have ha : natNotElem (stackAlloc m l bs true).allocId (frameLocalAllocIds ls) = false := by
      rw [hi]
      change (!Nat.beq m.nextAllocId m.nextAllocId && _) = false
      rw [Nat.beq_refl]
      rfl
    apply extract_spills h
    rw [calleeLiveAllocations_cons_frame ha]
    rfl
  · rw [release_frame, hp, release, deallocate_extend h.2.1]
    rfl

theorem cleanup_pair {cm : CallerMemory} {m : MemoryState}
    {l₁ l₂ : LayoutData} {bs₁ bs₂ : List AllocByte}
    {ls : List LocalSlot} (h : Restored cm m)
    (hi : frameLocalAllocIds ls = [m.nextAllocId, m.nextAllocId + 1])
    (hp : places ls = [address m, address (extend m l₁ bs₁ true)]) :
    Cleanup cm (extend (extend m l₁ bs₁ true) l₂ bs₂ true)
      (extend (extend m l₁ bs₁ false) l₂ bs₂ false) ls := by
  refine ⟨extract_pair h _ _ _ _ hi, ?_,
    (h.extend_dead _ _).extend_dead _ _⟩
  rw [release_frame, hp]
  exact release_pair h.2.1 _ _ _ _

end Anneal.MirSymExec.V2.ProgramExec
