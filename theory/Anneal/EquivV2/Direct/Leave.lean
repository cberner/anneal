-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Direct.Stmt

public section

/-!
# Returns with and without the locals of one side
(`Anneal.EquivV2.Direct.Leave`)

A frame frees its memory when it returns. Then both sides have the same memory,
except for that of the callers.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' : List LocalSlot}

/-- A frame without memory frees nothing. -/
theorem free_none : ∀ {ls : List LocalSlot}, (∀ s, s ∈ ls →
    ∀ p, s ≠ .indirect p) → deallocateFrameLocalsV2 m ls = .ok m
  | [], _ => rfl
  | s :: ls, h => by
    unfold deallocateFrameLocalsV2
    rw [dealloc_local (h s (.head _))]
    exact free_none (fun s hs => h s (.tail _ hs))

/-- The first side frees all memory of the slots `ls`. -/
theorem free_mems : ∀ {ls : List LocalSlot} {m : MemoryState},
    (∀ s, s ∈ ls → ∀ p, s = .indirect p →
      p.offset = 0 ∧ m'.nextAllocId ≤ p.allocId) →
    Mems (fun a => (∃ p, .indirect p ∈ ls ∧ p.allocId = a) ∨ Rest a) m m' →
    deallocateFrameLocalsV2 m ls = .ok m₁ →
      Mems Rest m₁ m' ∧ ∀ {a : AllocId} {al : Allocation}, look m a = some al →
        (∀ p, .indirect p ∈ ls → p.allocId ≠ a) → look m₁ a = some al
  | [], m, _, hM, h => by
    injection h with h
    subst h
    exact ⟨hM.mono fun _ _ _ ha => match ha with
      | .inl ⟨_, hp, _⟩ => by cases hp
      | .inr ha => ha, fun hA _ => hA⟩
  | s :: ls, m, hI, hM, h => by
    unfold deallocateFrameLocalsV2 at h
    cases hD : deallocateLocal m s with
    | error e => rw [hD] at h; injection h
    | ok m2 =>
      rw [hD] at h
      dsimp only at h
      have hI' := fun s hs => hI s (.tail _ hs)
      have hOpen : (∀ p, s ≠ .indirect p) → Mems Rest m₁ m' ∧
          ∀ {a : AllocId} {al : Allocation}, look m a = some al →
            (∀ p, .indirect p ∈ s :: ls → p.allocId ≠ a) →
              look m₁ a = some al := by
        intro hO
        rw [dealloc_local hO] at hD
        injection hD with hD
        subst hD
        have ih := free_mems hI' (hM.mono fun _ _ _ ha => match ha with
          | .inl ⟨p, hp, hE⟩ => by
            cases hp with
            | head => exact absurd rfl (hO p)
            | tail _ hp => exact .inl ⟨p, hp, hE⟩
          | .inr ha => .inr ha) h
        exact ⟨ih.1, fun hA hN => ih.2 hA fun p hp => hN p (.tail _ hp)⟩
      cases s with
      | indirect p =>
        have hp := hI _ (.head _) p rfl
        have hD : deallocateStack m ⟨p.allocId, 0⟩ = .ok m2 := by
          rw [← hp.1]
          exact hD
        exact match hM.free_one hp.2 hD
            (Own' := fun a => (∃ p, .indirect p ∈ ls ∧ p.allocId = a) ∨ Rest a)
            (fun j hj ha => match ha with
              | .inl ⟨q, hq, hE⟩ => by
                cases hq with
                | head => exact absurd hE.symm hj
                | tail _ hq => exact .inl ⟨q, hq, hE⟩
              | .inr ha => .inr ha) with
        | ⟨k1, _, k3, _⟩ => by
          have ih := free_mems hI' k1 h
          exact ⟨ih.1, fun hA hN => ih.2
            ((k3 (fun hE => hN p (.head _) hE.symm)).trans hA)
            fun q hq => hN q (.tail _ hq)⟩
      | _ => exact hOpen fun _ hE => by injection hE

theorem mem_get {α : Type} : ∀ {xs : List α} {x : α}, x ∈ xs →
    ∃ k, Trusted.MirSemantics.getElem? xs k = some x
  | _ :: _, _, .head _ => ⟨0, rfl⟩
  | _ :: _, _, .tail _ h => match mem_get h with | ⟨k, hk⟩ => ⟨k + 1, hk⟩

/-- Both frames return. -/
theorem Rel.leave (hR : Rel Rest cs tys tys' ls ls' m m')
    (h : deallocateFrameLocalsV2 m ls = .ok m₁)
    (h' : deallocateFrameLocalsV2 m' ls' = .ok m₁') :
    m₁' = m' ∧ Mems Rest m₁ m' ∧ Stays ls m m' m₁ := by
  rw [free_none (fun s hs p hp => by
    exact match mem_get hs with
    | ⟨k, hk⟩ => hR.slots.noMem k p (hp ▸ hk))] at h'
  injection h' with h'
  have hF := free_mems (Rest := Rest) (ls := ls) (fun s hs p hp => by
    exact match mem_get hs with
    | ⟨k, hk⟩ => by
      subst hp
      exact match hR.slots.slot (hR.slots.own_of hk) with
      | ⟨_, _, _, _, _, _, h3, _, h5⟩ => by
        have hE := getElem_inj h3 hk
        subst hE
        exact match h5.2 with
        | .inl ⟨_, h6, _⟩ => absurd rfl (h6 p)
        | .inr ⟨a, _, h6, h7, _⟩ => by
          injection h6 with h6
          subst h6
          exact ⟨rfl, h7⟩)
    (hR.mems.mono fun _ _ _ ha => match ha with
      | .inl ⟨_, p, hp, hE⟩ => .inl ⟨p, mem_of_getElem? hp, hE⟩
      | .inr ha => .inr ha) h
  exact ⟨h'.symm, hF.1, fun hA _ hI => hF.2 hA fun p hp hE =>
    match mem_get hp with | ⟨k, hk⟩ => hI ⟨k, p, hk, hE⟩⟩

/-- Both frames return the same value. -/
theorem Rel.result (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cs 0 = some .same) {t t' : MirTy}
    {v v' : Val} (h : returned m t ls = .ok v)
    (h' : returned m' t' ls' = .ok v') : v' = v := by
  exact match hR.same hc with
  | ⟨_, s, _, _, h3, h4, h5⟩ => by
    unfold returned at h h'
    rw [h3] at h
    rw [h4] at h'
    cases s with
    | indirect p => exact absurd rfl (h5 p)
    | immediate o =>
      cases o with
      | none => injection h
      | some w =>
        injection h with h
        injection h' with h'
        exact h'.symm.trans h
    | _ => injection h

/-! ## The memory that a caller sees -/

theorem natNotElem_iff {i : Nat} : ∀ {xs : List Nat},
    natNotElem i xs = true ↔ ¬ i ∈ xs
  | [] => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | x :: xs => by
    have ih := natNotElem_iff (i := i) (xs := xs)
    constructor
    · intro h hm
      have h : (!Nat.beq i x && natNotElem i xs) = true := h
      cases hm with
      | head =>
        have hB := bool_and_left h
        rw [nat_beq_refl] at hB
        injection hB
      | tail _ hm => exact ih.mp (bool_and_right h) hm
    · intro h
      change (!Nat.beq i x && natNotElem i xs) = true
      rw [ih.mpr fun hm => h (.tail _ hm)]
      cases hB : Nat.beq i x with
      | true => rw [nat_eq_of_beq hB] at h; exact absurd (.head _) h
      | false => rfl

theorem frameIds_mem {i : AllocId} : ∀ {ls : List LocalSlot},
    i ∈ frameLocalAllocIds ls ↔ InMem ls i
  | [] => ⟨fun h => (by cases h), fun h => match h with
    | ⟨_, _, h, _⟩ => (by injection h)⟩
  | s :: ls => by
    have ih := frameIds_mem (i := i) (ls := ls)
    have hTail : InMem ls i → InMem (s :: ls) i := fun h => match h with
      | ⟨k, p, h1, h2⟩ => ⟨k + 1, p, h1, h2⟩
    have hBack : InMem (s :: ls) i → (∃ p, s = .indirect p ∧ p.allocId = i) ∨
        InMem ls i := fun h => match h with
      | ⟨0, p, h1, h2⟩ => .inl ⟨p, by injection h1, h2⟩
      | ⟨k + 1, p, h1, h2⟩ => .inr ⟨k, p, h1, h2⟩
    have hOther : (∀ p, s ≠ .indirect p) → frameLocalAllocIds (s :: ls) =
        frameLocalAllocIds ls → (i ∈ frameLocalAllocIds (s :: ls) ↔
          InMem (s :: ls) i) := by
      intro hN hE
      rw [hE]
      exact ⟨fun h => hTail (ih.mp h), fun h => match hBack h with
        | .inl ⟨p, hp, _⟩ => absurd hp (hN p)
        | .inr h => ih.mpr h⟩
    cases s with
    | indirect p =>
      constructor
      · intro h
        have h : i ∈ p.allocId :: frameLocalAllocIds ls := h
        cases h with
        | head => exact ⟨0, p, rfl, rfl⟩
        | tail _ h => exact hTail (ih.mp h)
      · intro h
        change i ∈ p.allocId :: frameLocalAllocIds ls
        exact match hBack h with
        | .inl ⟨q, hq, hE⟩ => by
          injection hq with hq
          subst hq
          subst hE
          exact .head _
        | .inr h => .tail _ (ih.mpr h)
    | _ => exact hOther (fun _ hE => by injection hE) rfl

theorem callee_append (cids fids : List AllocId) :
    ∀ xs ys : List Allocation, calleeLiveAllocations cids fids (xs ++ ys) =
      calleeLiveAllocations cids fids xs ++ calleeLiveAllocations cids fids ys
  | [], _ => rfl
  | x :: xs, ys => by
    have ih := callee_append cids fids xs ys
    change (if (x.live && Mutability.beq x.mutability .mut &&
        natNotElem x.allocId cids && natNotElem x.allocId fids) = true then
          x :: calleeLiveAllocations cids fids (xs ++ ys)
        else calleeLiveAllocations cids fids (xs ++ ys)) =
      (if (x.live && Mutability.beq x.mutability .mut &&
        natNotElem x.allocId cids && natNotElem x.allocId fids) = true then
          x :: calleeLiveAllocations cids fids xs
        else calleeLiveAllocations cids fids xs) ++ _
    rw [ih]
    cases x.live && Mutability.beq x.mutability .mut &&
      natNotElem x.allocId cids && natNotElem x.allocId fids <;> rfl

/-- The live memory of the frame is not left behind. -/
theorem callee_own (cids fids : List AllocId) : ∀ {ys : List Allocation},
    (∀ a, a ∈ ys → a.live = true → a.allocId ∈ fids) →
      calleeLiveAllocations cids fids ys = []
  | [], _ => rfl
  | y :: ys, h => by
    have ih := callee_own cids fids (fun a ha => h a (.tail _ ha))
    unfold calleeLiveAllocations
    cases hL : y.live with
    | false => exact ih
    | true =>
      have hN : natNotElem y.allocId fids = false := by
        cases hN : natNotElem y.allocId fids with
        | false => rfl
        | true =>
          exact absurd (h y (.head _) hL) (natNotElem_iff.mp hN)
      rw [hN, Bool.and_false]
      exact ih

/-- Constants are not left behind. -/
theorem callee_const (cids fids : List AllocId) : ∀ {ys : List Allocation},
    (∀ a, a ∈ ys → a.mutability = .shared) →
      calleeLiveAllocations cids fids ys = []
  | [], _ => rfl
  | y :: ys, h => by
    have ih := callee_const cids fids (fun a ha => h a (.tail _ ha))
    unfold calleeLiveAllocations
    rw [h y (.head _), show Mutability.beq .shared .mut = false from rfl,
      Bool.and_false]
    exact ih

/-- The frame of the original has no memory that both sides have. -/
theorem callee_ids (cids fids : List AllocId) : ∀ {xs : List Allocation},
    (∀ a, a ∈ xs → ¬ a.allocId ∈ fids) →
      calleeLiveAllocations cids fids xs = calleeLiveAllocations cids [] xs
  | [], _ => rfl
  | x :: xs, h => by
    have ih := callee_ids cids fids (fun a ha => h a (.tail _ ha))
    unfold calleeLiveAllocations
    rw [ih, natNotElem_iff.mpr (h x (.head _))]
    rfl

theorem find_of_mem {a : Allocation} : ∀ {xs : List Allocation}, a ∈ xs →
    ∃ a', findAllocation a.allocId xs = some a'
  | [], h => (by cases h)
  | x :: xs, h => by
    rw [findAllocation_cons]
    cases hB : Nat.beq x.allocId a.allocId with
    | true => exact ⟨x, rfl⟩
    | false =>
      cases h with
      | head => rw [nat_beq_refl] at hB; injection hB
      | tail _ h => exact find_of_mem h

theorem caller_same : ∀ {orig : List Allocation},
    (∀ a, a ∈ orig → look m a.allocId = look m' a.allocId) →
      extractCallerAllocations m orig = extractCallerAllocations m' orig
  | [], _ => rfl
  | a :: orig, h => by
    have ih := caller_same (fun a ha => h a (.tail _ ha))
    have hA : findAllocation a.allocId m.allocations =
      findAllocation a.allocId m'.allocations := h a (.head _)
    unfold extractCallerAllocations
    dsimp only
    rw [ih, hA]

/-- Both sides leave the same memory to the caller of the entry function. -/
theorem Rel.extract (hR : Rel (fun _ => False) cs tys tys' ls ls' m m')
    {cm : CallerMemory}
    (hcm : ∀ a, a ∈ cm.allocations → a.allocId < m'.nextAllocId) :
    extractReturnMemoryV2 cm m' ls' = extractReturnMemoryV2 cm m ls := by
  have hIds : frameLocalAllocIds ls' = [] := by
    cases hF : frameLocalAllocIds ls' with
    | nil => rfl
    | cons i is =>
      exact match frameIds_mem.mp (hF ▸ .head _ : i ∈ frameLocalAllocIds ls')
        with
      | ⟨k, p, hk, _⟩ => absurd hk (hR.slots.noMem k p)
  have hCaller := caller_same (orig := cm.allocations)
    (fun a ha => hR.mems.look_below (hcm a ha))
  have hCallee : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds ls) m.allocations =
        calleeLiveAllocations (allocIdsOf cm.allocations) [] m'.allocations :=
    match hR.mems.split with
    | ⟨ys, xs, h1, _, h3, h4⟩ => by
      rw [h1, callee_append, callee_append,
        callee_const _ _ (ys := ys) (fun a ha => (h4 a ha).1), List.nil_append,
        callee_own _ _ (ys := xs) (fun a ha hL => by
          exact match h3 a ha hL with
          | .inl h => frameIds_mem.mpr h
          | .inr h => h.elim), List.append_nil]
      refine callee_ids _ _ (fun a ha hI => ?_)
      exact match find_of_mem ha, frameIds_mem.mp hI with
      | ⟨a', hA⟩, ⟨k, p, hk, hE⟩ => by
        have hLt := hR.mems.low hA
        exact match hR.slots.slot (hR.slots.own_of hk) with
        | ⟨_, _, _, _, _, _, j3, _, j5⟩ => by
          have hE' := getElem_inj j3 hk
          subst hE'
          exact match j5.2 with
          | .inl ⟨_, j6, _⟩ => absurd rfl (j6 p)
          | .inr ⟨b, _, j6, j7, _⟩ => by
            injection j6 with j6
            subst j6
            have hE : b = a.allocId := hE
            subst hE
            exact absurd (Nat.lt_of_lt_of_le hLt j7) (Nat.lt_irrefl _)
  unfold extractReturnMemoryV2 extractCallerMemory
  rw [hIds, hCaller, hCallee]

end

end Anneal.EquivV2.Direct
