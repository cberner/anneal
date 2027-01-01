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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Beq
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Table

public section

/-!
# Leaving two frames (`Anneal.EquivV2.Leave`)

Both sides return the same value and free the same memory if the return value
and the locals in memory have the same entries.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The entries of the locals that are in memory, if they are known. -/
@[expose] noncomputable def inMem (es : List Entry) : List Loc → Option (List Nat)
  | [] => some []
  | l :: σ =>
    match l with
    | .any => none
    | .at n =>
      match nth es n with
      | none => none
      | some e =>
        match inMem es σ with
        | none => none
        | some ns =>
          match e.mem with
          | true => some (n :: ns)
          | false => some ns
    | .plain | .live | .dead | .uninit | .part _ => inMem es σ

/-- Whether both sides return the same value and leave the same memory. -/
@[expose] noncomputable def sameReturn (es : List Entry) (σ₁ σ₂ : List Loc) :
    Bool :=
  match entryOf es σ₁ 0, entryOf es σ₂ 0, inMem es σ₁, inMem es σ₂ with
  | some (n, _), some (n', _), some ns, some ns' =>
    Nat.beq n n' && listEq Nat.beq ns ns'
  | _, _, _, _ => false

/-- The slots that are in memory. -/
@[expose] def memSlots : List LocalSlot → List LocalSlot
  | [] => []
  | .indirect p :: ls => .indirect p :: memSlots ls
  | _ :: ls => memSlots ls

theorem free_memSlots : ∀ (ls : List LocalSlot) (m : MemoryState),
    deallocateFrameLocalsV2 m ls = deallocateFrameLocalsV2 m (memSlots ls)
  | [], _ => rfl
  | .indirect p :: ls, m => by
    change ((match deallocateLocal m (.indirect p) with
      | .error k => .error k
      | .ok m1 => deallocateFrameLocalsV2 m1 ls) :
        Except FaultKind MemoryState) =
      (match deallocateLocal m (.indirect p) with
      | .error k => .error k
      | .ok m1 => deallocateFrameLocalsV2 m1 (memSlots ls))
    cases deallocateLocal m (.indirect p) with
    | error k => rfl
    | ok m1 => exact free_memSlots ls m1
  | .immediate _ :: ls, m => free_memSlots ls m
  | .dead :: ls, m => free_memSlots ls m
  | .partialTuple _ :: ls, m => free_memSlots ls m
  | .movedEnumDiscr _ :: ls, m => free_memSlots ls m

theorem ids_memSlots : ∀ ls : List LocalSlot,
    frameLocalAllocIds ls = frameLocalAllocIds (memSlots ls)
  | [] => rfl
  | .indirect p :: ls => congrArg (List.cons p.allocId) (ids_memSlots ls)
  | .immediate _ :: ls => ids_memSlots ls
  | .dead :: ls => ids_memSlots ls
  | .partialTuple _ :: ls => ids_memSlots ls
  | .movedEnumDiscr _ :: ls => ids_memSlots ls

/-- What a description of a local says about memory. -/
@[expose] def SlotFits (ρ : List LocalSlot) (s : Option LocalSlot) : Loc → Prop
  | .any => True
  | .at n => s ≠ none ∧ Trusted.MirSemantics.getElem? ρ n = s
  | _ => ∀ p, s ≠ some (.indirect p)

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot} {tys : List MirTy} {ls : List LocalSlot} {σ : List Loc}

theorem slotFits (h : Tracks tys ls σ (tysOf es) ρ) {k : LocalId} {l : Loc}
    (hk : Trusted.MirSemantics.getElem? σ k = some l) :
    SlotFits ρ (Trusted.MirSemantics.getElem? ls k) l := by
  have hL := h.loc hk
  cases l with
  | any => exact trivial
  | plain => exact hL
  | live =>
    exact match hL with
    | ⟨o, ho⟩ => fun p hp => by rw [ho] at hp; cases hp
  | dead => exact fun p hp => by rw [show _ = _ from hL] at hp; cases hp
  | uninit => exact fun p hp => by rw [show _ = _ from hL] at hp; cases hp
  | part n =>
    exact match hL with
    | ⟨_, _, _, _, _, h3, _⟩ => fun p hp => by rw [h3] at hp; cases hp
  | «at» n =>
    exact match hL with
    | ⟨_, s, _, _, h3, h4⟩ =>
      ⟨fun hc => (by rw [h3] at hc; injection hc), h4.trans h3.symm⟩

/-- The slots in memory are those of the entries that `inMem` lists. -/
theorem inMem_ok (hT : TableOk vt m es ρ) : ∀ {σ : List Loc}
    {ls : List LocalSlot} {ns : List Nat}, σ.length = ls.length →
    (∀ {k : Nat} {l : Loc}, Trusted.MirSemantics.getElem? σ k = some l →
      SlotFits ρ (Trusted.MirSemantics.getElem? ls k) l) →
    inMem es σ = some ns →
    (memSlots ls).map some = ns.map (fun n => Trusted.MirSemantics.getElem? ρ n)
  | [], [], ns, _, _, h => by injection h with h; subst h; rfl
  | [], _ :: _, _, hl, _, _ => by injection hl
  | _ :: _, [], _, hl, _, _ => by injection hl
  | l :: σ, s :: ls, ns, hl, hF, h => by
    have hl' : σ.length = ls.length := Nat.succ.inj hl
    have hF' : ∀ {k : Nat} {l : Loc},
        Trusted.MirSemantics.getElem? σ k = some l →
          SlotFits ρ (Trusted.MirSemantics.getElem? ls k) l :=
      fun {k l} hk => hF (k := k + 1) hk
    have h0 : SlotFits ρ (some s) l := hF (k := 0) rfl
    have hPlain : (∀ p, some s ≠ some (LocalSlot.indirect p)) →
        inMem es σ = some ns → (memSlots (s :: ls)).map some =
          ns.map (fun n => Trusted.MirSemantics.getElem? ρ n) := by
      intro hs h
      have ih := inMem_ok hT hl' hF' h
      cases s with
      | indirect p => exact absurd rfl (hs p)
      | _ => exact ih
    cases l with
    | any => injection h
    | plain => exact hPlain h0 h
    | live => exact hPlain h0 h
    | dead => exact hPlain h0 h
    | uninit => exact hPlain h0 h
    | part n => exact hPlain h0 h
    | «at» n =>
      unfold inMem at h
      dsimp only at h
      cases he : Trusted.MirSemantics.getElem? es n with
      | none => rw [nth_eq, he] at h; injection h
      | some e =>
        cases hr : inMem es σ with
        | none => rw [nth_eq, he, hr] at h; injection h
        | some ns' =>
          rw [nth_eq, he, hr] at h
          dsimp only at h
          exact match hT.slot he with
          | ⟨s', h1, h2⟩ => by
            have hs : s' = s := by
              have h3 := h0.2
              rw [h1] at h3
              injection h3
            subst hs
            unfold Entry.Ok at h2
            cases hM : e.mem with
            | true =>
              rw [hM] at h h2
              injection h with h
              subst h
              exact match h2 with
              | ⟨p, hp⟩ => by
                subst hp
                have ih := inMem_ok hT hl' hF' hr
                change some (LocalSlot.indirect p) :: (memSlots ls).map some =
                  Trusted.MirSemantics.getElem? ρ n :: _
                rw [h1, ih]
            | false =>
              rw [hM] at h h2
              injection h with h
              subst h
              exact match h2 with
              | ⟨v, hv, _⟩ => hPlain (fun p hp => by
                  injection hp with hp
                  rw [hv] at hp
                  injection hp) hr

theorem map_some_inj {α : Type} : ∀ {xs ys : List α},
    xs.map some = ys.map some → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | x :: xs, y :: ys, h => by
    injection h with h1 h2
    injection h1 with h1
    rw [h1, map_some_inj h2]

/-- Both frames return the same slot and have the same slots in memory. -/
structure Leaves (tys₁ tys₂ : List MirTy) (ls₁ ls₂ : List LocalSlot) : Prop where
  ty : Trusted.MirSemantics.getElem? tys₁ 0 =
    Trusted.MirSemantics.getElem? tys₂ 0
  slot : Trusted.MirSemantics.getElem? ls₁ 0 =
    Trusted.MirSemantics.getElem? ls₂ 0
  mem : memSlots ls₁ = memSlots ls₂

theorem sameReturn_ok (hT : TableOk vt m es ρ) {tys₁ tys₂ : List MirTy}
    {ls₁ ls₂ : List LocalSlot} {σ₁ σ₂ : List Loc}
    (h₁ : Tracks tys₁ ls₁ σ₁ (tysOf es) ρ)
    (h₂ : Tracks tys₂ ls₂ σ₂ (tysOf es) ρ)
    (h : sameReturn es σ₁ σ₂ = true) : Leaves tys₁ tys₂ ls₁ ls₂ := by
  unfold sameReturn at h
  cases he₁ : entryOf es σ₁ 0 with
  | none => rw [he₁] at h; injection h
  | some q₁ =>
    cases he₂ : entryOf es σ₂ 0 with
    | none => rw [he₁, he₂] at h; injection h
    | some q₂ =>
      cases hm₁ : inMem es σ₁ with
      | none => rw [he₁, he₂, hm₁] at h; injection h
      | some ns₁ =>
        cases hm₂ : inMem es σ₂ with
        | none => rw [he₁, he₂, hm₁, hm₂] at h; injection h
        | some ns₂ =>
          rw [he₁, he₂, hm₁, hm₂] at h
          exact match q₁, q₂, he₁, he₂, h with
          | (n₁, e₁), (n₂, e₂), he₁, he₂, h => by
            have hn := nat_eq_of_beq (bool_and_left h)
            have hns := listEq_sound (f := Nat.beq)
              (fun h => nat_eq_of_beq h) (bool_and_right h)
            subst hn
            subst hns
            have h3 := (entryOf_inv he₁).2
            rw [(entryOf_inv he₂).2] at h3
            injection h3 with h3
            subst h3
            exact match h₁.entry hT he₁, h₂.entry hT he₂ with
            | ⟨s₁, a1, a2, a3, _⟩, ⟨s₂, b1, b2, b3, _⟩ => by
              rw [a3] at b3
              refine ⟨a1.trans b1.symm, (a2.trans b3).trans b2.symm, ?_⟩
              exact map_some_inj ((inMem_ok hT h₁.len
                (fun hk => slotFits h₁ hk) hm₁).trans (inMem_ok hT h₂.len
                  (fun hk => slotFits h₂ hk) hm₂).symm)

end

theorem Leaves.value {tys₁ tys₂ : List MirTy} {ls₁ ls₂ : List LocalSlot}
    (h : Leaves tys₁ tys₂ ls₁ ls₂) (m : MemoryState) (ty : MirTy) :
    returned m ty ls₁ = returned m ty ls₂ := by
  unfold returned
  rw [h.slot]

theorem Leaves.free {tys₁ tys₂ : List MirTy} {ls₁ ls₂ : List LocalSlot}
    (h : Leaves tys₁ tys₂ ls₁ ls₂) (m : MemoryState) :
    deallocateFrameLocalsV2 m ls₁ = deallocateFrameLocalsV2 m ls₂ := by
  rw [free_memSlots ls₁, free_memSlots ls₂, h.mem]

theorem Leaves.extract {tys₁ tys₂ : List MirTy} {ls₁ ls₂ : List LocalSlot}
    (h : Leaves tys₁ tys₂ ls₁ ls₂) (cm : CallerMemory) (m : MemoryState) :
    extractReturnMemoryV2 cm m ls₁ = extractReturnMemoryV2 cm m ls₂ := by
  unfold extractReturnMemoryV2
  rw [ids_memSlots ls₁, ids_memSlots ls₂, h.mem]

end Anneal.EquivV2
