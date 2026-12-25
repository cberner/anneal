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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Pointee
public import Anneal.EquivV2.Alloc
public import Anneal.EquivV2.Inv
public import Anneal.EquivV2.Reads
public import Anneal.EquivV2.Store
public import Anneal.EquivV2.Table

public section

/-!
# Which allocations a write changes (`Anneal.EquivV2.Changes`)

A store, a step of an iterator, or a new local changes at most one allocation
that existed before. What was read from the other ones is still there.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- `m'` is `m` after allocation `b` changed, if there is one, and others were
added. -/
structure Changes (b : Option AllocId) (m m' : MemoryState) : Prop where
  next : m.nextAllocId ≤ m'.nextAllocId
  same : ∀ {a : AllocId}, b ≠ some a → a < m.nextAllocId →
    look m' a = look m a

theorem Changes.refl (b : Option AllocId) (m : MemoryState) : Changes b m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Changes.trans {b : Option AllocId} {m₁ m₂ m₃ : MemoryState}
    (h₁ : Changes b m₁ m₂) (h₂ : Changes b m₂ m₃) : Changes b m₁ m₃ :=
  ⟨Nat.le_trans h₁.next h₂.next, fun hb ha =>
    (h₂.same hb (Nat.lt_of_lt_of_le ha h₁.next)).trans (h₁.same hb ha)⟩

theorem Changes.weaken {b : Option AllocId} {m m' : MemoryState}
    (h : Changes none m m') : Changes b m m' :=
  ⟨h.next, fun _ ha => h.same (fun hc => by injection hc) ha⟩

theorem replace_changes {m : MemoryState} (a : Allocation) :
    Changes (some a.allocId) m
      { m with allocations := replaceAllocation a m.allocations } :=
  ⟨Nat.le_refl _, fun hb _ =>
    findAllocation_replace_other a (fun hc => hb (congrArg some hc.symm)) _⟩

theorem writeBytes_changes {m m' : MemoryState} {pl : MemPlace} {al : Nat}
    {bs : List AllocByte} (h : writeBytes m pl al bs = .ok m') :
    Changes (some pl.allocId) m m' := by
  unfold writeBytes at h
  induction ha : findAllocation pl.allocId m.allocations with
  | none => rw [ha] at h; injection h
  | some a =>
    rw [ha] at h
    dsimp only at h
    have hId := findAllocation_id ha
    induction h1 : Nat.beq bs.length 0 with
    | true =>
      rw [h1] at h
      change (if !isAligned a pl.offset al then _ else _) = _ at h
      induction h2 : !isAligned a pl.offset al with
      | true => rw [h2] at h; injection h
      | false =>
        rw [h2] at h
        injection h with h
        subst h
        exact .refl _ _
    | false =>
      rw [h1] at h
      change (if !a.live || !isInBounds a pl.offset bs.length ||
        !isAligned a pl.offset al then _ else _) = _ at h
      induction h2 : (!a.live || !isInBounds a pl.offset bs.length ||
          !isAligned a pl.offset al) with
      | true => rw [h2] at h; injection h
      | false =>
        rw [h2] at h
        induction h3 : a.mutability with
        | shared => rw [h3] at h; injection h
        | «mut» =>
          rw [h3] at h
          injection h with h
          subst h
          rw [← hId]
          exact replace_changes (m := m) { splice a pl.offset bs with
            mutability := .mut }

theorem store_changes {m m' : MemoryState} {t : MirTy} {pl : MemPlace} {v : Val}
    (h : storeIndirectV2 m t pl v = .ok m') :
    Changes (some pl.allocId) m m' := by
  unfold storeIndirectV2 at h
  induction hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    rw [hL] at h
    dsimp only at h
    induction hE : encodeValV2 profileV2TargetEndian t v with
    | error k => rw [hE] at h; injection h
    | ok bs => rw [hE] at h; exact writeBytes_changes h

theorem dealloc_changes {m m' : MemoryState} {pl : MemPlace}
    (h : deallocateLocal m (.indirect pl) = .ok m') :
    Changes (some pl.allocId) m m' := by
  have h : deallocateStack m pl = .ok m' := h
  unfold deallocateStack at h
  induction h1 : !Nat.beq pl.offset 0 with
  | true => rw [h1] at h; injection h
  | false =>
    rw [h1] at h
    induction ha : findAllocation pl.allocId m.allocations with
    | none => rw [ha] at h; injection h
    | some a =>
      rw [ha] at h
      have hId := findAllocation_id ha
      induction h2 : a.live with
      | false =>
        change (if !a.live then _ else _) = _ at h
        rw [h2] at h
        injection h
      | true =>
        change (if !a.live then _ else _) = _ at h
        rw [h2] at h
        induction h3 : a.mutability with
        | shared => rw [h3] at h; injection h
        | «mut» =>
          rw [h3] at h
          injection h with h
          subst h
          rw [← hId]
          exact replace_changes (m := m) { dead a with mutability := .mut }

theorem allocStack_changes (m : MemoryState) (lay : LayoutData) :
    Changes none m (allocateStack m lay).1 := by
  refine ⟨Nat.le_succ _, fun {a} _ ha => ?_⟩
  change findAllocation a (m.allocations ++ [freshStack m lay]) =
    findAllocation a m.allocations
  rw [findAllocation_append]
  induction findAllocation a m.allocations with
  | some x => rfl
  | none =>
    change (if Nat.beq m.nextAllocId a then _ else _) = _
    induction hb : Nat.beq m.nextAllocId a with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq hb] at ha
      exact absurd ha (Nat.lt_irrefl _)

/-- Moving a value into memory allocates the next address. -/
theorem promote_changes {m m' : MemoryState} {t t' : MirTy} {o : Option Val}
    {mp : MemPlace} {ls : List LocalSlot}
    (h : promoteLocalToMemory [t] [.immediate o] m 0 = .ok (t', mp, ls, m')) :
    Changes none m m' ∧ mp.allocId = m.nextAllocId ∧
      m.nextAllocId < m'.nextAllocId := by
  have hA := allocStack_changes m
  have h : (match layoutOfTyV2 t with
    | none => Except.error FaultKind.unsupported
    | some lay =>
      match o with
      | none => .ok (t, (allocateStack m lay).2,
          [LocalSlot.indirect (allocateStack m lay).2], (allocateStack m lay).1)
      | some v =>
        match storeIndirectV2 (allocateStack m lay).1 t (allocateStack m lay).2
            v with
        | .error k => .error k
        | .ok m₂ => .ok (t, (allocateStack m lay).2,
            [LocalSlot.indirect (allocateStack m lay).2], m₂)) =
      .ok (t', mp, ls, m') := by
    refine Eq.trans ?_ h
    induction hL : layoutOfTyV2 t with
    | none =>
      change _ = (match layoutOfTyV2 t with | none => _ | some lay => _)
      rw [hL]
    | some lay =>
      change _ = (match layoutOfTyV2 t with | none => _ | some lay => _)
      rw [hL]
      induction o with
      | none => rfl
      | some v =>
        change (match storeIndirectV2 (allocateStack m lay).1 t
            (allocateStack m lay).2 v with | .error k => _ | .ok m₂ => _) =
          (match storeIndirectV2 (allocateStack m lay).1 t
            (allocateStack m lay).2 v with | .error k => _ | .ok m₂ => _)
        induction storeIndirectV2 (allocateStack m lay).1 t (allocateStack m lay).2
          v <;> rfl
  induction hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    rw [hL] at h
    have hLt : m.nextAllocId < (allocateStack m lay).1.nextAllocId :=
      Nat.lt_succ_self _
    induction o with
    | none =>
      injection h with h
      injection h with _ h
      injection h with h1 h
      injection h with _ h2
      subst h1
      subst h2
      exact ⟨hA lay, rfl, hLt⟩
    | some v =>
      dsimp only at h
      induction hS : storeIndirectV2 (allocateStack m lay).1 t
          (allocateStack m lay).2 v with
      | error k => rw [hS] at h; injection h
      | ok m₂ =>
        rw [hS] at h
        injection h with h
        injection h with _ h
        injection h with h1 h
        injection h with _ h2
        subst h1
        subst h2
        have hC := store_changes hS
        refine ⟨⟨Nat.le_trans (hA lay).next hC.next, fun {a} _ ha => ?_⟩, rfl,
          Nat.lt_of_lt_of_le hLt hC.next⟩
        refine (hC.same (fun hc => ?_) (Nat.lt_trans ha hLt)).trans
          ((hA lay).same (fun hc => by injection hc) ha)
        injection hc with hc
        have hc : m.nextAllocId = a := hc
        rw [hc] at ha
        exact absurd ha (Nat.lt_irrefl _)

/-- A reference to a constant allocates its memory. -/
theorem const_changes {m m' : MemoryState} {c : ConstOperand} {t : MirTy}
    {τ : List MirTy} {ρ ls : List LocalSlot} {o : Option Val}
    (hc : refConstOk c = true)
    (h : evalOperandToSlotV2 τ ρ m (.constant c) = .ok (t, o, ls, m')) :
    Changes none m m' := by
  exact match c, hc, h with
  | ⟨ty, lit⟩, hc, h => by
    induction lit with
    | rodataRef bs al off n =>
      have h : evalRodataRefConstV2 ty bs al off n ρ m = .ok (t, o, ls, m') := h
      have hU := allocRodataMemory_upd m (bs.map rodataByteToAllocByte) al
      have hOk : ∀ {t' : MirTy} {o' : Option Val}, (.ok (t', o', ρ,
          (allocRodataMemory m (bs.map rodataByteToAllocByte) al).1) :
          Except FaultKind
            (MirTy × Option Val × List LocalSlot × MemoryState)) =
            .ok (t, o, ls, m') → Changes none m m' := fun h => by
        injection h with h
        injection h with _ h
        injection h with _ h
        injection h with _ h
        subst h
        exact ⟨hU.next, fun {a} _ ha => hU.other a (fun hc => by
          rw [hc] at ha
          exact absurd ha (Nat.lt_irrefl _))⟩
      cases ty with
      | ref mu pt =>
        induction mu with
        | «mut» => cases n <;> cases pt <;> injection hc
        | shared =>
          have hLast : ∀ {pt : MirTy} {v : Val} {r : Except FaultKind
              (MirTy × Option Val × List LocalSlot × MemoryState)},
              (r = .ok (t, o, ls, m') → Changes none m m') →
              (match refValidInMem (allocRodataMemory m
                  (bs.map rodataByteToAllocByte) al).1 .shared pt v with
                | .error k => Except.error k
                | .ok () => r) = .ok (t, o, ls, m') → Changes none m m' := by
            intro pt v r hr h
            induction hV : refValidInMem (allocRodataMemory m
                (bs.map rodataByteToAllocByte) al).1 .shared pt v with
            | error k => rw [hV] at h; injection h
            | ok u => rw [hV] at h; exact hr h
          induction n with
          | none =>
            rw [rodata_sized] at h
            exact hLast hOk (ok_check (ok_check h).2).2
          | some n =>
            cases pt with
            | slice e => exact hLast hOk (ok_check (ok_check h).2).2
            | str =>
              exact hLast (fun h => hOk (ok_check h).2)
                (ok_check (ok_check h).2).2
            | _ => injection hc
      | _ => induction n <;> injection hc
    | _ => injection hc

/-- The types of `a..b` and of `(a..b).rev()` for `usize`. -/
@[expose] noncomputable def isRange : MirTy → Bool
  | .struct_ _ [t] => MirTy.beq t (.range (.int .isize false))
  | t => MirTy.beq t (.range (.int .isize false))

theorem rangeStep_changes {m m' : MemoryState} {b : Bool} {pl : MemPlace}
    {v : Val}
    (h : storeRangeStep m b (.range (.int .isize false)) pl v = .ok m') :
    Changes (some pl.allocId) m m' := by
  cases v with
  | range lo hi =>
    induction b with
    | true =>
      have h : storeIndirectV2 m (.int .isize false)
        ⟨pl.allocId, pl.offset + 8⟩ (iteratorUsize hi.toNat) = .ok m' := h
      exact store_changes (pl := ⟨pl.allocId, pl.offset + 8⟩) h
    | false =>
      have h : storeIndirectV2 m (.int .isize false) pl
        (iteratorUsize lo.toNat) = .ok m' := h
      exact store_changes h
  | _ => injection h

theorem rangeProgress_changes {m m' : MemoryState} {t : MirTy} {pl : MemPlace}
    {v : Val} (hT : isRange t = true)
    (h : storeRangeProgress m t pl v = .ok m') :
    Changes (some pl.allocId) m m' := by
  have hOne : MirTy.beq t (.range (.int .isize false)) = true →
      Changes (some pl.allocId) m m' := fun hT => by
    have hT := mirTy_beq_sound _ _ hT
    subst hT
    exact rangeStep_changes h
  cases t with
  | struct_ l fs =>
    cases fs with
    | nil => exact hOne hT
    | cons f fs =>
      cases fs with
      | cons f' fs => exact hOne hT
      | nil =>
        have hF := mirTy_beq_sound _ _ hT
        subst hF
        cases v with
        | tuple vs =>
          cases vs with
          | nil => injection h
          | cons v vs =>
            cases vs with
            | cons v' vs => injection h
            | nil =>
              have h : (match l.fieldOffsets with
                | [off] => storeRangeStep m true (.range (.int .isize false))
                    ⟨pl.allocId, pl.offset + off⟩ v
                | _ => .error .unsupported) = .ok m' := h
              cases hO : l.fieldOffsets with
              | nil => rw [hO] at h; injection h
              | cons o os =>
                cases os with
                | cons o' os => rw [hO] at h; injection h
                | nil =>
                  rw [hO] at h
                  exact rangeStep_changes (pl := ⟨pl.allocId, pl.offset + o⟩) h
        | _ => injection h
  | _ => exact hOne hT

/-- The place of an iterator is in the allocation of its reference. -/
theorem endpoint_home {m : MemoryState} {t : MirTy} {lay : LayoutData}
    {p : PtrVal} {pl : MemPlace} {v : Val}
    (h : loadMutSwapEndpointV2 m t lay p = .ok (some pl, v)) :
    p.allocId = some pl.allocId := by
  unfold loadMutSwapEndpointV2 at h
  induction hp : p.allocId with
  | none =>
    rw [hp] at h
    have h := (ok_check h).2
    induction hD : decodeValV2 profileV2TargetEndian t [] with
    | error k => rw [hD] at h; injection h
    | ok o => rw [hD] at h; cases o <;> cases h
  | some a =>
    rw [hp] at h
    dsimp only at h
    induction hA : findAllocation a m.allocations with
    | none => rw [hA] at h; injection h
    | some al =>
      rw [hA] at h
      have h := (ok_check h).2
      induction hL : loadIndirectV2 m t ⟨a, p.offsetBytes.toNat⟩ with
      | error k => rw [hL] at h; injection h
      | ok o =>
        rw [hL] at h
        induction o with
        | none => injection h
        | some w => cases h; rfl

/-- A step of an iterator changes the allocation of the iterator. -/
theorem iterator_changes {m m' : MemoryState} {t : MirTy} {p : PtrVal} {v : Val}
    {step : Val → Except FaultKind (Val × Val)}
    {store : MemPlace → Val → Except FaultKind MemoryState}
    (hS : ∀ {pl : MemPlace} {w : Val} {m₁ : MemoryState},
      store pl w = .ok m₁ → Changes (some pl.allocId) m m₁)
    (h : execIteratorNext m t p step store = .ok (v, m')) :
    Changes p.allocId m m' := by
  unfold execIteratorNext at h
  induction h1 : refValidInMem m .mut t (.ptr p) with
  | error k => rw [h1] at h; injection h
  | ok u =>
    rw [h1] at h
    induction h2 : layoutOfTyV2 t with
    | none => rw [h2] at h; injection h
    | some lay =>
      rw [h2] at h
      dsimp only at h
      induction h3 : loadMutSwapEndpointV2 m t lay p with
      | error k => rw [h3] at h; injection h
      | ok q =>
        exact match q, h3 with
        | (none, _), h3 => by rw [h3] at h; injection h
        | (some pl, w), h3 => by
          rw [h3] at h
          dsimp only at h
          rw [endpoint_home h3]
          induction h4 : step w with
          | error k => rw [h4] at h; injection h
          | ok q =>
            have hStore : ∀ {i u : Val}, (match store pl u with
                | .error k => Except.error k
                | .ok m₁ => .ok (i, m₁)) = .ok (v, m') →
                  Changes (some pl.allocId) m m' := by
              intro i u h
              induction h5 : store pl u with
              | error k => rw [h5] at h; injection h
              | ok m₁ =>
                rw [h5] at h
                injection h with h
                injection h with _ h
                subst h
                exact hS h5
            exact match q, h4 with
            | (i, u), h4 => by
              rw [h4] at h
              cases i with
              | optionVal o =>
                induction o with
                | some x => exact hStore h
                | none =>
                  injection h with h
                  injection h with _ h
                  subst h
                  exact .refl _ _
              | _ => exact hStore h

/-- The memory after a store that had a result. -/
theorem wrote {r : Except FaultKind MemoryState} {ρ ρ' : List LocalSlot}
    {m' : MemoryState} (h : (match r with
      | .ok m₁ => Except.ok (ρ, m₁)
      | .error k => .error k) = .ok (ρ', m')) : r = .ok m' := by
  induction r with
  | error k => injection h
  | ok m₁ =>
    injection h with h
    injection h with _ h
    rw [h]

/-- A write through a pointer without provenance changes nothing. -/
theorem wroteNone {b : Bool} {r : Except FaultKind (List AllocByte)}
    {ρ ρ' : List LocalSlot} {m m' : MemoryState}
    (h : (if b = true then Except.error FaultKind.undefined
      else match r with
        | .error k => .error k
        | .ok [] => .ok (ρ, m)
        | .ok (_ :: _) => .error .unsupported) = .ok (ρ', m')) : m = m' := by
  have h := (ok_check h).2
  induction r with
  | error k => injection h
  | ok bs =>
    cases bs with
    | cons x xs => injection h
    | nil =>
      injection h with h
      injection h with _ h

section
variable {m m' : MemoryState} {ρ ρ' : List LocalSlot} {v : Val} {d : MirTy}

/-- A store through a pointer changes the allocation that it points into. -/
theorem writeDeref_changes {pt : MirTy} {lay : LayoutData} {p : PtrVal}
    (h : writePlaceDestV2 ρ m (.deref pt lay p) d v = .ok (ρ', m')) :
    Changes p.allocId m m' := by
  unfold writePlaceDestV2 at h
  have h := (ok_check h).2
  dsimp only at h
  induction hp : p.allocId with
  | none =>
    rw [hp] at h
    have hE := wroteNone (r := encodeValV2 profileV2TargetEndian pt v) h
    subst hE
    exact .refl _ _
  | some a =>
    rw [hp] at h
    dsimp only at h
    induction hA : findAllocation a m.allocations with
    | none => rw [hA] at h; injection h
    | some al =>
      rw [hA] at h
      exact store_changes (pl := ⟨a, p.offsetBytes.toNat⟩)
        (wrote (r := storeIndirectV2 m pt ⟨a, p.offsetBytes.toNat⟩ v)
          (ok_check h).2)

theorem storeDeref_changes {τ : List MirTy} {q : LocalId} {w : Val}
    {dest : PlaceDestV2}
    (hs : Trusted.MirSemantics.getElem? ρ q = some (.immediate (some w)))
    (hR : resolvePlaceDestV2 τ ρ m ⟨q, [.deref]⟩ d = .ok dest)
    (hW : writePlaceDestV2 ρ m dest d v = .ok (ρ', m')) :
    Changes (homeOf w) m m' := by
  have hDest : ∃ pt lay p, w = .ptr p ∧ dest = .deref pt lay p := by
    induction hT : Trusted.MirSemantics.getElem? τ q with
    | none =>
      unfold resolvePlaceDestV2 at hR
      change (match Trusted.MirSemantics.getElem? τ q,
        Trusted.MirSemantics.getElem? ρ q with
        | some _, some .dead => _
        | some ptrTy, some slot => _
        | _, _ => _) = _ at hR
      rw [hT] at hR
      injection hR
    | some t =>
      have hPtr : ∀ {mu : Mutability} {pt : MirTy},
          (if isUnsizedTy pt || !MirTy.beq pt d then
            Except.error FaultKind.unsupported
          else if !Mutability.beq mu .mut then .error .undefined
          else match layoutOfTyV2 pt with
            | none => .error .unsupported
            | some lay =>
              match w with
              | .ptr p => .ok (PlaceDestV2.deref pt lay p)
              | _ => .error .unsupported) = .ok dest →
            ∃ pt lay p, w = .ptr p ∧ dest = .deref pt lay p := by
        intro mu pt h
        have h := (ok_check (ok_check h).2).2
        induction h3 : layoutOfTyV2 pt with
        | none => rw [h3] at h; injection h
        | some lay =>
          rw [h3] at h
          cases w with
          | ptr p => injection h with h; exact ⟨pt, lay, p, rfl, h.symm⟩
          | _ => injection h
      unfold resolvePlaceDestV2 at hR
      change (match Trusted.MirSemantics.getElem? τ q,
        Trusted.MirSemantics.getElem? ρ q with
        | some _, some .dead => _
        | some ptrTy, some slot => _
        | _, _ => _) = _ at hR
      rw [hT, hs] at hR
      cases t with
      | ref mu pt =>
        refine hPtr (mu := mu) (pt := pt) (Eq.trans ?_ hR)
        cases w <;> rfl
      | rawPtr mu pt =>
        refine hPtr (mu := mu) (pt := pt) (Eq.trans ?_ hR)
        cases w <;> rfl
      | _ => injection hR
  exact match hDest with
  | ⟨pt, lay, p, h1, h2⟩ => by
    subst h1
    subst h2
    exact writeDeref_changes hW

/-- A write to a local changes the allocation of the local, if it has one. -/
theorem writeLocal_changes {k : LocalId}
    (h : writePlaceDestV2 ρ m (.local k) d v = .ok (ρ', m')) :
    ∃ b, Changes b m m' ∧ ∀ {a : AllocId}, b = some a → ∃ p,
      Trusted.MirSemantics.getElem? ρ k = some (.indirect p) ∧
        p.allocId = a := by
  have hNo : (match Trusted.MirSemantics.setElem? ρ k (.immediate (some v)) with
      | some ls => Except.ok (ls, m)
      | none => .error FaultKind.unsupported) = .ok (ρ', m') →
      ∃ b, Changes b m m' ∧ ∀ {a : AllocId}, b = some a → ∃ p,
        Trusted.MirSemantics.getElem? ρ k = some (.indirect p) ∧
          p.allocId = a := by
    intro h
    induction hS : Trusted.MirSemantics.setElem? ρ k (.immediate (some v)) with
    | none => rw [hS] at h; injection h
    | some ls =>
      rw [hS] at h
      injection h with h
      injection h with _ h
      subst h
      exact ⟨none, .refl _ _, fun hc => by injection hc⟩
  unfold writePlaceDestV2 at h
  have h := (ok_check h).2
  dsimp only at h
  induction hk : Trusted.MirSemantics.getElem? ρ k with
  | none => rw [hk] at h; injection h
  | some s =>
    rw [hk] at h
    induction s with
    | dead => injection h
    | indirect p =>
      refine ⟨some p.allocId, store_changes (wrote h), fun hc => ?_⟩
      injection hc with hc
      exact ⟨p, rfl, hc⟩
    | _ => rw [hk] at hNo; exact hNo h

/-- Every write to memory changes at most one allocation. -/
theorem write_changes {dest : PlaceDestV2} (hI : inMemory dest = true)
    (h : writePlaceDestV2 ρ m dest d v = .ok (ρ', m')) :
    ∃ b, Changes b m m' := by
  have hSt : ∀ {t : MirTy} {pl : MemPlace},
      storeIndirectV2 m t pl v = .ok m' → ∃ b, Changes b m m' :=
    fun h => ⟨_, store_changes h⟩
  have hAt : ∀ {t : MirTy} {pl : MemPlace} {al : Nat},
      storeIndirectAtV2 m t pl al v = .ok m' → ∃ b, Changes b m m' := by
    intro t pl al h
    unfold storeIndirectAtV2 at h
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      dsimp only at h
      induction hE : encodeValV2 profileV2TargetEndian t v with
      | error k => rw [hE] at h; injection h
      | ok bs => rw [hE] at h; exact ⟨_, writeBytes_changes h⟩
  have hNone : m = m' → ∃ b, Changes b m m' := fun h => by
    subst h
    exact ⟨none, .refl _ _⟩
  induction dest with
  | «local» k => injection hI
  | localProj k t ps => injection hI
  | deref pt lay p => exact ⟨_, writeDeref_changes h⟩
  | indirectProj t pl off => exact hSt (wrote (ok_check h).2)
  | indirectProjAt t pl off al => exact hAt (wrote (ok_check h).2)
  | derefProjected pt lay t off p =>
    unfold writePlaceDestV2 at h
    have h := (ok_check h).2
    dsimp only at h
    induction hp : p.allocId with
    | none =>
      rw [hp] at h
      exact hNone (wroteNone (r := encodeValV2 profileV2TargetEndian t v) h)
    | some a =>
      rw [hp] at h
      dsimp only at h
      induction hA : findAllocation a m.allocations with
      | none => rw [hA] at h; injection h
      | some al => rw [hA] at h; exact hSt (wrote (ok_check h).2)
  | derefProjectedAt pt lay t off al p =>
    unfold writePlaceDestV2 at h
    have h := (ok_check h).2
    dsimp only at h
    induction hp : p.allocId with
    | none =>
      rw [hp] at h
      exact hNone (wroteNone (r := encodeValV2 profileV2TargetEndian t v) h)
    | some a =>
      rw [hp] at h
      dsimp only at h
      induction hA : findAllocation a m.allocations with
      | none => rw [hA] at h; injection h
      | some al => rw [hA] at h; exact hAt (wrote (ok_check h).2)
  | derefSlice t a off =>
    unfold writePlaceDestV2 at h
    have h := (ok_check h).2
    dsimp only at h
    induction hA : findAllocation a m.allocations with
    | none => rw [hA] at h; injection h
    | some al => rw [hA] at h; exact hSt (wrote (ok_check h).2)
  | derefSliceAt t a off al =>
    unfold writePlaceDestV2 at h
    have h := (ok_check h).2
    dsimp only at h
    induction hA : findAllocation a m.allocations with
    | none => rw [hA] at h; injection h
    | some al => rw [hA] at h; exact hAt (wrote (ok_check h).2)

end

/-- The buffer of a valid `Vec` is not in the allocation of its handle. -/
theorem vec_apart {m : MemoryState} {w w' : IntWidth} {s : Bool} {a : AllocId}
    {o : UInt64} {bp : PtrVal} {cap len : UInt64}
    (h : refValidInMem m .mut (.vec (.int w s)) (.ptr ⟨some a, o, w'⟩) =
      .ok ())
    (hL : loadIndirectV2 m (.vec (.int w s)) ⟨a, o.toNat⟩ =
      .ok (some (.vec bp cap len))) : bp.allocId ≠ some a := by
  have hP : pointeeLeaves (.vec (.int w s)) = some (⟨24, 3⟩, [(0, .vec w s)]) :=
    by induction w <;> induction s <;> rfl
  have hLay : layoutOfTyV2 (.vec (.int w s)) = some ⟨24, 3⟩ := by
    induction w <;> induction s <;> rfl
  rw [refValid_eq_thinValid hP] at h
  unfold thinValid at h
  unfold loadIndirectV2 at hL
  rw [hLay] at hL
  dsimp only at hL
  induction ha : look m a with
  | none => rw [ha] at h; injection h
  | some al =>
    rw [ha] at h
    dsimp only at h
    induction h1 : (!al.live || !isInBounds al o.toNat 24 ||
        !isAligned al o.toNat 3) with
    | true => rw [h1] at h; injection h
    | false =>
      rw [h1] at h
      induction h2 : (Mutability.beq .mut .mut && Nat.blt 0 24 &&
          !Mutability.beq al.mutability .mut) with
      | true => rw [h2] at h; injection h
      | false =>
        rw [h2] at h
        have hG := bool_or_eq_false h1
        have hG' := bool_or_eq_false hG.1
        have hIn : o.toNat + 24 ≤ al.bytes.length :=
          (nat_ble_iff _ _).mp (bool_not_false_eq_true hG'.2)
        rw [readBytes_ok ha (bool_not_false_eq_true hG'.1)
          (bool_not_false_eq_true hG.2) hIn] at hL
        dsimp only at hL
        rw [hL] at h
        dsimp only at h
        rw [recOwnedValidFrom_eq] at h
        have hIn' : 0 + 24 ≤ (al.bytes.drop o.toNat).length := by
          rw [Nat.zero_add, length_drop]
          exact le_sub_of_add_le hIn
        have hWalk := (decode_leaves m true (al.bytes.drop o.toNat)
          (.vec (.int w s)) 0 [(0, .vec w s)] ⟨24, 3⟩ (.vec bp cap len) rfl hLay
          hIn' hL).2 [a]
        have h : (match ownWalk m true (.vec (.int w s)) (.vec bp cap len)
          [a] with
          | .ok _ => Except.ok ()
          | .error k => .error k) = .ok () := h
        rw [hWalk, bufWalk_vec] at h
        have hDec : decodeVecHandleV2 .little
            (((al.bytes.drop o.toNat).drop 0).take 24) =
              some (.vec bp cap len) := by
          rw [decode_vec_eq, length_take_of_le _ _ (by
            rw [length_drop]
            exact le_sub_of_add_le hIn)] at hL
          injection hL
        rw [hDec] at h
        dsimp only at h
        rw [recEnterBuf_int_eq] at h
        intro hc
        have hE : enterVis [a] bp = none := by
          unfold enterVis
          rw [hc]
          change (if allocIdListContains a [a] then _ else _) = _
          rw [show allocIdListContains a [a] = true from by
            change (Nat.beq a a || _) = true
            rw [nat_beq_refl]
            rfl]
          rfl
        rw [hE] at h
        injection h

section
variable {vt : List VTableDesc} {m m' : MemoryState} {args : List (MirTy × Val)}
  {d : MirTy} {v : Val}

theorem ofExcept_ok {r : Except FaultKind (Val × MemoryState)}
    (h : CoreCallOutcome.ofExcept r = .ok v m') : r = .ok (v, m') := by
  induction r with
  | error k => injection h
  | ok q => exact match q, h with | (_, _), h => by cases h; rfl

/-- The argument of `next`. -/
theorem next_args {op : CoreCallOp} (hop : op = .rangeNext ∨ op = .sliceNext)
    (h : ∀ k, coreRun vt m op args d ≠ .fault k) :
    ∃ t p, args = [(.ref .mut t, .ptr p)] := by
  induction hop with
  | inl e | inr e =>
    subst e
    exact match args, h with
    | [], h => (h _ rfl).elim
    | [(t, w)], h => by
      cases t with
      | ref mu pt =>
        induction mu with
        | shared => exact (h _ rfl).elim
        | «mut» =>
          cases w with
          | ptr p => exact ⟨pt, p, rfl⟩
          | _ => exact (h _ rfl).elim
      | _ => exact (h _ rfl).elim
    | (t, w) :: b :: bs, h => by
      refine (h .unsupported ?_).elim
      cases t with
      | ref mu pt => cases mu <;> cases w <;> rfl
      | _ => rfl

/-- `next` of a range or of a slice iterator changes the iterator only. -/
theorem next_changes {op : CoreCallOp} (hop : op = .rangeNext ∨ op = .sliceNext)
    (h : coreRun vt m op args d = .ok v m') :
    ∃ t p, args = [(.ref .mut t, .ptr p)] ∧
      ((op = .rangeNext → isRange t = true) → Changes p.allocId m m') := by
  exact match next_args hop (fun k hF => nomatch hF.symm.trans h) with
  | ⟨pt, p, hA⟩ => by
    subst hA
    refine ⟨pt, p, rfl, fun hT => ?_⟩
    induction hop with
    | inl e =>
      subst e
      have h : CoreCallOutcome.ofExcept (if isUsizeRangeIter pt &&
          MirTy.beq d (.option (.int .isize false)) then
        execIteratorNext m pt p rangeIteratorNextValue
          (storeRangeProgress m pt)
        else match rangeIterIndexTy? pt with
          | some (w, s) =>
            if MirTy.beq d (.option (.int w s)) then
              execIteratorNext m pt p intRangeIteratorNextValue
                (storeRangeProgress m pt)
            else .error .unsupported
          | none => .error .unsupported) = .ok v m' := h
      have h := ofExcept_ok h
      induction hG : isUsizeRangeIter pt &&
          MirTy.beq d (.option (.int .isize false)) with
      | false =>
        rw [hG] at h
        induction hI : rangeIterIndexTy? pt with
        | none => rw [hI] at h; injection h
        | some q =>
          induction q with
          | mk w s =>
            rw [hI] at h
            dsimp only at h
            induction hD : MirTy.beq d (.option (.int w s)) with
            | false => rw [hD] at h; injection h
            | true =>
              rw [hD] at h
              exact iterator_changes (rangeProgress_changes (hT rfl)) h
      | true =>
        rw [hG] at h
        exact iterator_changes (rangeProgress_changes (hT rfl)) h
    | inr e =>
      subst e
      have h : (match sliceIteratorItem pt with
        | none => CoreCallOutcome.fault .unsupported
        | some item =>
          if !isSliceIteratorState pt || !MirTy.beq d (.option item) then
            .fault .unsupported
          else CoreCallOutcome.ofExcept (execIteratorNext m pt p
            (sliceNextValue m pt p) (storeIndirectV2 m pt))) = .ok v m' := h
      induction hI : sliceIteratorItem pt with
      | none => rw [hI] at h; injection h
      | some item =>
        rw [hI] at h
        dsimp only at h
        induction hG : !isSliceIteratorState pt ||
            !MirTy.beq d (.option item) with
        | true => rw [hG] at h; injection h
        | false =>
          rw [hG] at h
          exact iterator_changes store_changes (ofExcept_ok h)

theorem ptrAdd_home {m : MemoryState} {n i : Nat} {p q : PtrVal}
    (h : ptrAddInMem m n p i = .ok q) : q.allocId = p.allocId := by
  unfold ptrAddInMem at h
  dsimp only at h
  induction h1 : !Nat.blt (i * n) isizeMaxBytes with
  | true => rw [h1] at h; induction hp : p.allocId <;> rw [hp] at h <;> injection h
  | false =>
    rw [h1] at h
    induction hp : p.allocId with
    | none =>
      rw [hp] at h
      dsimp only at h
      induction h2 : Nat.beq (i * n) 0 with
      | false => rw [h2] at h; injection h
      | true => rw [h2] at h; injection h with h; subst h; exact hp
    | some a =>
      rw [hp] at h
      dsimp only at h
      induction h2 : findAllocation a m.allocations with
      | none => rw [h2] at h; injection h
      | some al =>
        rw [h2] at h
        dsimp only at h
        induction h3 : (!al.live ||
            !Nat.ble (p.offsetBytes.toNat + i * n) al.bytes.length) with
        | true => rw [h3] at h; injection h
        | false => rw [h3] at h; injection h with h; subst h; rfl

/-- A reference to an element of a `Vec` does not point to the `Vec` itself. -/
theorem index_apart {w : IntWidth} {s : Bool} {p : PtrVal} {a : AllocId}
    {i : UInt64} (hp : p.allocId = some a)
    (h : evalVecIndexOutcome m .mut (.int w s) p i = .ok v m') :
    homeOf v ≠ some a := by
  unfold evalVecIndexOutcome at h
  dsimp only at h
  induction h1 : readVecFromRef m (Mutability.beq .mut .mut) (.int w s) p with
  | error k => rw [h1] at h; injection h
  | ok q =>
    rw [h1] at h
    have hB : q.ptr.allocId ≠ some a := by
      induction p with
      | mk pa o w' =>
        have hp : pa = some a := hp
        subst hp
        have h1 : (if !isOwnedDataTyV2 (.int w s) then
            Except.error FaultKind.unsupported
          else match refValidInMem m .mut (.vec (.int w s))
              (.ptr ⟨some a, o, w'⟩) with
            | .error k => .error k
            | .ok () =>
              match loadIndirectV2 m (.vec (.int w s)) ⟨a, o.toNat⟩ with
              | .ok (some (.vec bp cap len)) =>
                match vecValidInMem m true ⟨.int w s, bp, cap, len⟩ with
                | .error k => .error k
                | .ok () => .ok ⟨.int w s, bp, cap, len⟩
              | .ok _ => .error .undefined
              | .error k => .error k) = .ok q := h1
        induction h2 : !isOwnedDataTyV2 (.int w s) with
        | true => rw [h2] at h1; injection h1
        | false =>
          rw [h2] at h1
          induction h3 : refValidInMem m .mut (.vec (.int w s))
              (.ptr ⟨some a, o, w'⟩) with
          | error k => rw [h3] at h1; injection h1
          | ok u =>
            rw [h3] at h1
            dsimp only at h1
            induction h4 : loadIndirectV2 m (.vec (.int w s)) ⟨a, o.toNat⟩ with
            | error k => rw [h4] at h1; injection h1
            | ok x =>
              induction x with
              | none => rw [h4] at h1; injection h1
              | some x =>
                cases x with
                | vec bp cap len =>
                  rw [h4] at h1
                  dsimp only at h1
                  induction h5 : vecValidInMem m true ⟨.int w s, bp, cap, len⟩ with
                  | error k => rw [h5] at h1; injection h1
                  | ok u =>
                    rw [h5] at h1
                    injection h1 with h1
                    subst h1
                    exact vec_apart h3 h4
                | _ => rw [h4] at h1; injection h1
    induction h2 : layoutOfTyV2 (.int w s) with
    | none => rw [h2] at h; injection h
    | some lay =>
      rw [h2] at h
      dsimp only at h
      induction h3 : !Nat.blt i.toNat q.len.toNat with
      | true => rw [h3] at h; injection h
      | false =>
        rw [h3] at h
        induction h4 : ptrAdvanceElem m lay.size q.ptr i.toNat with
        | error k => rw [h4] at h; injection h
        | ok r =>
          rw [h4] at h
          dsimp only at h
          induction h5 : refValidInMem m .mut (.int w s) (.ptr r) with
          | error k => rw [h5] at h; injection h
          | ok u =>
            rw [h5] at h
            injection h with h _
            subst h
            have hR : r.allocId = q.ptr.allocId := by
              unfold ptrAdvanceElem at h4
              induction hZ : Nat.beq lay.size 0 with
              | true => rw [hZ] at h4; injection h4 with h4; rw [h4]
              | false => rw [hZ] at h4; exact ptrAdd_home h4
            change r.allocId ≠ some a
            rw [hR]
            exact hB

end

end Anneal.EquivV2
