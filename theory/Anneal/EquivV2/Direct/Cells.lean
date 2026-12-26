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
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Inv
public import Anneal.EquivV2.Loads
public import Anneal.EquivV2.Direct.Memory

public section

/-!
# What the memory of a local holds (`Anneal.EquivV2.Direct.Cells`)

The original has a local in memory after a reference to it was taken. `Holds`
says which value is there. `ConstRef` says to which value a reference to a
constant points.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Allocation `a` is the memory of a local of type `t`. It has the value `o`.
If `o` is `none`, nothing is known about the value. -/
@[expose] def Holds (m : MemoryState) (a : AllocId) (t : MirTy)
    (o : Option Val) : Prop :=
  ∃ al lay, look m a = some al ∧ (al.live = true ∧ al.mutability = .mut) ∧
    layoutOfTyV2 t = some lay ∧ 0 < lay.size ∧
    al.alignLog2 = lay.alignLog2 ∧ al.bytes.length = lay.size ∧
    ∀ v, o = some v →
      decodeValV2 profileV2TargetEndian t al.bytes = .ok (some v)

/-- A reference to the start of allocation `a`. -/
@[expose] def refTo (a : AllocId) : Val :=
  .ptr ⟨some a, 0, .isize⟩

/-- The bytes of `al` from number `o` on are the value `v` of type `u`. -/
@[expose] def ValueAt (al : Allocation) (o : Nat) (u : MirTy) (v : Val) :
    Prop :=
  ∃ lay, layoutOfTyV2 u = some lay ∧
    decodeValV2 profileV2TargetEndian u ((al.bytes.drop o).take lay.size) =
      .ok (some v)

/-- `w` is a reference to a constant with the value `v` of type `u`. It can also
be a slice with all entries of an array. Only the first side has the memory of
the constant, which never changes. -/
@[expose] def ConstRef (m m' : MemoryState) (u : MirTy) (w v : Val) : Prop :=
  ∃ a al p, (w = .ptr p ∨
      ∃ e n, u = .array e n ∧ w = .slicePtr p (UInt64.ofNat n)) ∧
    p.allocId = some a ∧ m'.nextAllocId ≤ a ∧ look m a = some al ∧
      (al.mutability = .shared ∧ al.bytes.length < Nat.pow 2 64) ∧
        ValueAt al p.offsetBytes.toNat u v

section
variable {m m₁ m' : MemoryState} {a : AllocId} {t : MirTy} {v w : Val}
  {o : Option Val}

theorem Holds.congr (h : Holds m a t o) (hE : look m₁ a = look m a) :
    Holds m₁ a t o :=
  match h with
  | ⟨al, lay, h1, h2⟩ => ⟨al, lay, hE.trans h1, h2⟩

theorem Holds.load (h : Holds m a t (some v)) :
    loadIndirectV2 m t ⟨a, 0⟩ = .ok (some v) :=
  match h with
  | ⟨_, _, h1, h2, h3, _, h4, h5, h6⟩ =>
    load_whole h1 h2.1 h3 h4 h5 (h6 v rfl)

/-- The memory of constants stays. -/
theorem ConstRef.keep {m₁' : MemoryState} (h : ConstRef m m' t w v)
    (hN : m₁'.nextAllocId = m'.nextAllocId)
    (hK : ∀ {a : AllocId} {al : Allocation}, look m a = some al →
      m'.nextAllocId ≤ a → al.mutability = .shared → look m₁ a = some al) :
    ConstRef m₁ m₁' t w v :=
  match h with
  | ⟨a, al, p, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨a, al, p, h1, h2, hN ▸ h3, hK h4 h3 h5.1, h5, h6⟩

/-- The bytes after a write of the whole allocation. -/
theorem splice_whole {al : Allocation} {bs : List AllocByte}
    (h : bs.length = al.bytes.length) : (splice al 0 bs).bytes = bs := by
  change al.bytes.take 0 ++ bs ++ al.bytes.drop (0 + bs.length) = bs
  have h1 : al.bytes.drop (0 + bs.length) = [] := by
    rw [Nat.zero_add, h]
    exact drop_length _
  rw [h1, List.append_nil]
  rfl

/-- One side stores a value in the memory of a local. -/
theorem Holds.store {Own : AllocId → Prop} (h : Holds m a t o)
    (hM : Mems Own m m') (hi : m'.nextAllocId ≤ a) (hT : isCellTy t = true)
    (hw : checkValV2 w t = true) (hS : storeIndirectV2 m t ⟨a, 0⟩ w = .ok m₁) :
    Mems Own m₁ m' ∧ m₁.nextAllocId = m.nextAllocId ∧
      (∀ {j : AllocId}, j ≠ a → look m₁ j = look m j) ∧
        Holds m₁ a t (some w) := by
  exact match h, cell_codec hT hw with
  | ⟨al, lay, h1, h2, h3, h4, h5, h6, _⟩, ⟨lay', bs, h7, h8, h9, h10⟩ => by
    rw [h3] at h7
    injection h7 with h7
    subst h7
    unfold storeIndirectV2 at hS
    rw [h3] at hS
    dsimp only at hS
    rw [h8] at hS
    exact match hM.write_one hi hS with
    | ⟨k1, k2, k3, al', k4, k5⟩ => by
      rw [h1] at k4
      injection k4 with k4
      subst k4
      refine ⟨k1, k2, k3, ?_⟩
      exact match k5 with
      | .inl ⟨h0, _⟩ => by
        rw [← h9, h0] at h4
        exact absurd h4 (Nat.lt_irrefl _)
      | .inr k5 => by
        have hB : (splice al 0 bs).bytes = bs :=
          splice_whole (h9.trans h6.symm)
        exact ⟨splice al 0 bs, lay, k5, h2, h3, h4, h5, hB.symm ▸ h9,
          fun _ hE => by injection hE with hE; subst hE; exact hB.symm ▸ h10⟩

/-- One side moves a local into memory. -/
theorem promote_inv {Own : AllocId → Prop} {tys : List MirTy}
    {ls ls₁ : List LocalSlot} {k : LocalId} {t₁ : MirTy} {mp : MemPlace}
    (hM : Mems Own m m') (hT : isCellTy t = true)
    (hSz : ∀ lay, layoutOfTyV2 t = some lay → 0 < lay.size)
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate o))
    (hv : ∀ v, o = some v → checkValV2 v t = true)
    (h : promoteLocalToMemory tys ls m k = .ok (t₁, mp, ls₁, m₁)) :
    t₁ = t ∧ mp = ⟨m.nextAllocId, 0⟩ ∧
      Trusted.MirSemantics.setElem? ls k (.indirect ⟨m.nextAllocId, 0⟩) =
        some ls₁ ∧
      Mems (fun i => i = m.nextAllocId ∨ Own i) m₁ m' ∧
      m.nextAllocId < m₁.nextAllocId ∧
      (∀ {j : AllocId}, j ≠ m.nextAllocId → look m₁ j = look m j) ∧
      Holds m₁ m.nextAllocId t o := by
  unfold promoteLocalToMemory at h
  rw [ht, hs] at h
  dsimp only at h
  cases hLay : layoutOfTyV2 t with
  | none => rw [hLay] at h; injection h
  | some lay =>
    rw [hLay] at h
    dsimp only at h
    have hA := hM.alloc_one lay
      (Own' := fun i => i = m.nextAllocId ∨ Own i) (.inl rfl)
      (fun _ h => .inr h)
    have hMp : (allocateStack m lay).2 = ⟨m.nextAllocId, 0⟩ := rfl
    have hL : (freshStack m lay).bytes.length = lay.size :=
      List.length_replicate
    rw [hMp] at h
    cases o with
    | none =>
      dsimp only at h
      cases hSet : Trusted.MirSemantics.setElem? ls k
          (.indirect ⟨m.nextAllocId, 0⟩) with
      | none => rw [hSet] at h; injection h
      | some ls2 =>
        rw [hSet] at h
        injection h with h
        injection h with e1 h
        injection h with e2 h
        injection h with e3 e4
        subst e1
        subst e2
        subst e3
        subst e4
        exact ⟨rfl, rfl, rfl, hA.1, Nat.lt_succ_self _, hA.2.2,
          freshStack m lay, lay, hA.2.1, ⟨rfl, rfl⟩, hLay, hSz lay hLay, rfl,
          hL, fun _ hE => by injection hE⟩
    | some v =>
      exact match cell_codec hT (hv v rfl) with
      | ⟨lay', bs, h1, h2, h3, h4⟩ => by
        rw [hLay] at h1
        injection h1 with h1
        subst h1
        have h1 := hLay
        dsimp only at h
        cases hSt : storeIndirectV2 (allocateStack m lay).1 t ⟨m.nextAllocId, 0⟩
            v with
        | error k => rw [hSt] at h; injection h
        | ok m2 =>
          rw [hSt] at h
          dsimp only at h
          cases hSet : Trusted.MirSemantics.setElem? ls k
              (.indirect ⟨m.nextAllocId, 0⟩) with
          | none => rw [hSet] at h; injection h
          | some ls2 =>
            rw [hSet] at h
            injection h with h
            injection h with e1 h
            injection h with e2 h
            injection h with e3 e4
            subst e1
            subst e2
            subst e3
            subst e4
            unfold storeIndirectV2 at hSt
            rw [h1] at hSt
            dsimp only at hSt
            rw [h2] at hSt
            exact match hA.1.write_one hM.next hSt with
            | ⟨k1, k2, k3, al, k4, k5⟩ => by
              rw [hA.2.1] at k4
              injection k4 with k4
              subst k4
              have hP := hSz lay h1
              refine ⟨rfl, rfl, rfl, k1, ?_,
                fun hj => (k3 hj).trans (hA.2.2 hj), ?_⟩
              · rw [k2]
                exact Nat.lt_succ_self _
              · exact match k5 with
                | .inl ⟨h0, _⟩ => by
                  rw [← h3, h0] at hP
                  exact absurd hP (Nat.lt_irrefl _)
                | .inr k5 => by
                  have hB : (splice (freshStack m lay) 0 bs).bytes = bs :=
                    splice_whole (h3.trans hL.symm)
                  exact ⟨_, lay, k5, ⟨rfl, rfl⟩, h1, hP, rfl, hB.symm ▸ h3,
                    fun _ hE => by
                      injection hE with hE
                      subst hE
                      exact hB.symm ▸ h4⟩

/-- What a read of bytes returns. -/
theorem readBytes_inv {i : AllocId} {al : Allocation} {n sz k : Nat}
    {bs : List AllocByte} (ha : look m i = some al)
    (h : readBytes m ⟨i, n⟩ sz k = .ok bs) :
    bs = (al.bytes.drop n).take sz := by
  unfold readBytes at h
  rw [show findAllocation i m.allocations = some al from ha] at h
  dsimp only at h
  cases h0 : Nat.beq sz 0 with
  | true =>
    rw [h0] at h
    have h := (ok_check h).2
    injection h with h
    rw [nat_eq_of_beq h0, ← h]
    rfl
  | false =>
    rw [h0] at h
    have h := (ok_check h).2
    injection h with h
    exact h.symm

/-- A field that was decoded as part of a struct. -/
theorem decode_get {bs : List AllocByte} : ∀ {offs : List Nat}
    {tys : List MirTy} {vs : List Val} {i : Nat} {f : MirTy} {o : Nat},
    decodeStructFieldsV2 profileV2TargetEndian bs offs tys = .ok (some vs) →
    Trusted.MirSemantics.getElem? tys i = some f →
    Trusted.MirSemantics.getElem? offs i = some o →
    ∃ fl u, layoutOfTyV2 f = some fl ∧
      Trusted.MirSemantics.getElem? vs i = some u ∧
      decodeValV2 profileV2TargetEndian f ((bs.drop o).take fl.size) =
        .ok (some u)
  | _, [], _, _, _, _, _, hf, _ => by injection hf
  | [], _ :: _, _, _, _, _, h, _, _ => by injection h
  | off :: offs, ty :: tys, vs, i, f, o, h, hf, ho => by
    unfold decodeStructFieldsV2 at h
    cases h1 : layoutOfTyV2 ty with
    | none => rw [h1] at h; injection h
    | some fl =>
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeValV2 profileV2TargetEndian ty
          ((bs.drop off).take fl.size) with
      | error k => rw [h2] at h; injection h
      | ok ov =>
        cases h3 : decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
        | error k => rw [h2, h3] at h; cases ov <;> injection h
        | ok ovs =>
          rw [h2, h3] at h
          cases ov with
          | none => cases ovs <;> cases h
          | some u =>
            cases ovs with
            | none => injection h with h; injection h
            | some us =>
              injection h with h
              injection h with h
              subst h
              cases i with
              | zero =>
                injection hf with hf
                injection ho with ho
                subst hf
                subst ho
                exact ⟨fl, u, h1, rfl, h2⟩
              | succ i => exact decode_get h3 (i := i) hf ho

/-- Reading a field of a struct through a reference to a local gives the field
of its value. -/
theorem Holds.field {l : StructLayout} {fs : List MirTy} {i : Nat}
    {f : MirTy} {q : MirTy × Nat} (h : Holds m a (.struct_ l fs) (some v))
    (hP : projectMemoryLayoutV2 (.struct_ l fs) [.field i f] = .ok q)
    {ls ls₁ : List LocalSlot} {o : Option Val} {t₁ : MirTy}
    (hR : readDerefProjectedV2 ls m true (.struct_ l fs)
      (.immediate (some (refTo a))) [.field i f] = .ok (t₁, o, ls₁, m₁)) :
    ls₁ = ls ∧ m₁ = m ∧ ∃ u, o = some u ∧
      projectOneElemV2 (.struct_ l fs) v (.field i f) = .ok (t₁, u) := by
  exact match h with
  | ⟨al, lay, h1, h2, h3, h4, h5, h6, h7⟩ => by
    have h7 := h7 v rfl
    -- The field and its place.
    have hP' : (match Trusted.MirSemantics.getElem? fs i,
          Trusted.MirSemantics.getElem? l.fieldOffsets i with
        | some e, some off =>
          if !MirTy.beq e f then Except.error FaultKind.unsupported
          else .ok (e, off + 0)
        | _, _ => .error .unsupported) = .ok q := hP
    cases hf : Trusted.MirSemantics.getElem? fs i with
    | none => rw [hf] at hP'; injection hP'
    | some e =>
      cases ho : Trusted.MirSemantics.getElem? l.fieldOffsets i with
      | none => rw [hf, ho] at hP'; injection hP'
      | some off =>
        rw [hf, ho] at hP'
        dsimp only at hP'
        cases hb : !MirTy.beq e f with
        | true => rw [hb] at hP'; injection hP'
        | false =>
          rw [hb] at hP'
          injection hP' with hP'
          -- The value of the struct.
          rw [decode_struct_eq, h3] at h7
          dsimp only at h7
          rw [h6, nat_beq_refl] at h7
          cases hD : decodeStructFieldsV2 profileV2TargetEndian al.bytes
              l.fieldOffsets fs with
          | error k => rw [hD] at h7; injection h7
          | ok ovs =>
            cases ovs with
            | none => rw [hD] at h7; injection h7 with h7; injection h7
            | some vs =>
              rw [hD] at h7
              injection h7 with h7
              injection h7 with h7
              subst h7
              exact match decode_get hD hf ho with
              | ⟨fl, u, k1, k2, k3⟩ => by
                have hG : projectOneElemV2 (.struct_ l fs) (.tuple vs)
                    (.field i f) = .ok (e, u) := by
                  change (match Trusted.MirSemantics.getElem? fs i,
                      Trusted.MirSemantics.getElem? vs i with
                    | some elemTy, some elemVal =>
                      if !MirTy.beq elemTy f then
                        Except.error FaultKind.unsupported
                      else .ok (elemTy, elemVal)
                    | _, _ => .error .unsupported) = _
                  rw [hf, k2]
                  dsimp only
                  rw [hb]
                  rfl
                rw [hG]
                -- The load.
                unfold readDerefProjectedV2 at hR
                rw [show isUnsizedTy (.struct_ l fs) = false from rfl, h3, hP,
                  ← hP'] at hR
                dsimp only [refTo] at hR
                rw [k1] at hR
                dsimp only at hR
                rw [show findAllocation a m.allocations = some al from h1]
                  at hR
                dsimp only at hR
                have hN : (0 : UInt64).toNat + (off + 0) = off :=
                  Nat.zero_add off
                rw [hN] at hR
                have hL := (ok_check (ok_check hR).2).2
                -- Both kinds of loads decode the same bytes.
                have hEnd : ∀ {r : Except FaultKind (List AllocByte)},
                    (∀ {bs}, r = .ok bs → bs = (al.bytes.drop off).take
                      fl.size) →
                    (match (match r with
                      | .error k => Except.error k
                      | .ok bs => decodeValV2 profileV2TargetEndian e bs) with
                    | .error k => Except.error k
                    | .ok ov => .ok (e, ov, ls, m)) = .ok (t₁, o, ls₁, m₁) →
                    ls₁ = ls ∧ m₁ = m ∧ ∃ u', o = some u' ∧
                      (.ok (e, u) : Except FaultKind (MirTy × Val)) =
                        .ok (t₁, u') := by
                  intro r hr h
                  cases r with
                  | error k => injection h
                  | ok bs =>
                    rw [hr rfl] at h
                    dsimp only at h
                    rw [k3] at h
                    injection h with h
                    injection h with e1 h
                    injection h with e2 h
                    injection h with e3 e4
                    subst e1
                    exact ⟨e3.symm, e4.symm, u, e2.symm, rfl⟩
                unfold loadPlaceLeafAtV2 at hL
                cases hU : underAlignedPlaceAlignV2
                    (.rawPtr .shared (.struct_ l fs)) [.deref, .field i f] with
                | none =>
                  rw [hU] at hL
                  dsimp only at hL
                  unfold loadIndirectV2 at hL
                  rw [k1] at hL
                  exact hEnd (fun h => readBytes_inv h1 h) hL
                | some al' =>
                  rw [hU] at hL
                  dsimp only at hL
                  unfold loadIndirectAtV2 at hL
                  rw [k1] at hL
                  exact hEnd (fun h => readBytes_inv h1 h) hL

theorem initBytes_append : ∀ {xs ys : List AllocByte} {as bs : List UInt8},
    initBytes? xs = some as → initBytes? ys = some bs →
      initBytes? (xs ++ ys) = some (as ++ bs)
  | [], _, _, _, h, h' => by
    injection h with h
    subst h
    exact h'
  | .uninit :: _, _, _, _, h, _ => by injection h
  | .init b p :: xs, ys, as, bs, h, h' => by
    unfold initBytes? at h
    cases hx : initBytes? xs with
    | none => rw [hx] at h; injection h
    | some cs =>
      rw [hx] at h
      injection h with h
      subst h
      change (match initBytes? (xs ++ ys) with
        | some bs => some (b :: bs)
        | none => none) = some (b :: (cs ++ bs))
      rw [initBytes_append hx h']

theorem initBytes_drop : ∀ {n : Nat} {xs : List AllocByte} {as : List UInt8},
    initBytes? xs = some as → initBytes? (xs.drop n) = some (as.drop n)
  | 0, _, _, h => h
  | _ + 1, [], _, h => by
    injection h with h
    subst h
    rfl
  | _ + 1, .uninit :: _, _, h => by injection h
  | n + 1, .init b p :: xs, as, h => by
    unfold initBytes? at h
    cases hx : initBytes? xs with
    | none => rw [hx] at h; injection h
    | some cs =>
      rw [hx] at h
      injection h with h
      subst h
      exact initBytes_drop (n := n) hx

/-- The type `Range<usize>`. -/
@[expose] def rangeTy : MirTy := .range (.int .isize false)

theorem decode_range_eq (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian rangeTy bs =
      if !Nat.beq bs.length 16 then .error .unsupported
      else match initBytes? bs with
        | none => .ok none
        | some raw =>
          .ok (some (.range (UInt64.ofNat (decodeUInt .little (raw.take 8)))
            (UInt64.ofNat (decodeUInt .little (raw.drop 8))))) := rfl

/-- `next` of a range in the memory of a local writes only the start of the
range. The new value has the same end. -/
theorem Holds.step {Own : AllocId → Prop} {lo hi lo' : UInt64}
    (h : Holds m a rangeTy (some (.range lo hi))) (hM : Mems Own m m')
    (hi' : m'.nextAllocId ≤ a)
    (hS : storeRangeProgress m rangeTy ⟨a, 0⟩ (.range lo' hi) = .ok m₁) :
    Mems Own m₁ m' ∧ m₁.nextAllocId = m.nextAllocId ∧
      (∀ {j : AllocId}, j ≠ a → look m₁ j = look m j) ∧
        Holds m₁ a rangeTy (some (.range lo' hi)) := by
  have hS : storeIndirectV2 m (.int .isize false) ⟨a, 0⟩
    (iteratorUsize lo'.toNat) = .ok m₁ := hS
  exact match h with
  | ⟨al, lay, h1, h2, h3, h4, h5, h6, h7⟩ => by
    have h7 := h7 _ rfl
    have hLay : lay = ⟨16, 3⟩ := by
      have h3 : some (⟨16, 3⟩ : LayoutData) = some lay := h3
      injection h3 with h3
      exact h3.symm
    subst hLay
    -- The bytes of the new start.
    have hBits : (BitVec.ofNat 128 lo'.toNat).toNat = lo'.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_trans lo'.toBitVec.isLt (by decide))
    have hEnc : encodeValV2 profileV2TargetEndian (.int .isize false)
        (iteratorUsize lo'.toNat) =
          .ok ((encodeUInt .little 8 lo'.toNat).map
            (fun b => AllocByte.init b none)) := by
      have hC := iteratorUsize_ok lo'
      change (if !checkValV2 (iteratorUsize lo'.toNat) (.int .isize false) then
          Except.error FaultKind.unsupported
        else if !checkVal (iteratorUsize lo'.toNat) (.int .isize false) then
          Except.error FaultKind.unsupported
        else Except.ok ((encodeUInt .little 8
          (BitVec.ofNat 128 lo'.toNat).toNat).map
            (fun b => AllocByte.init b none))) = _
      rw [hC, show checkVal (iteratorUsize lo'.toNat) (.int .isize false) =
        true from hC, hBits]
      rfl
    have hEncLen : ((encodeUInt .little 8 lo'.toNat).map
        (fun b => AllocByte.init b none)).length = 8 := rfl
    -- The old bytes.
    rw [decode_range_eq] at h7
    have hOld := (ok_check h7).2
    cases hR : initBytes? al.bytes with
    | none => rw [hR] at hOld; injection hOld with hOld; injection hOld
    | some raw =>
      rw [hR] at hOld
      injection hOld with hOld
      injection hOld with hOld
      injection hOld with _ hHi
      unfold storeIndirectV2 at hS
      rw [show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl] at hS
      dsimp only at hS
      rw [hEnc] at hS
      exact match hM.write_one hi' hS with
      | ⟨k1, k2, k3, al', k4, k5⟩ => by
        rw [h1] at k4
        injection k4 with k4
        subst k4
        refine ⟨k1, k2, k3, ?_⟩
        exact match k5 with
        | .inl ⟨h0, _⟩ => by injection h0
        | .inr k5 => by
          have hB : (splice al 0 ((encodeUInt .little 8 lo'.toNat).map
              (fun b => AllocByte.init b none))).bytes =
              (encodeUInt .little 8 lo'.toNat).map
                (fun b => AllocByte.init b none) ++ al.bytes.drop 8 := rfl
          have hLen : ((encodeUInt .little 8 lo'.toNat).map
              (fun b => AllocByte.init b none) ++ al.bytes.drop 8).length =
                16 := by
            rw [List.length_append, hEncLen, length_drop, h6]
            rfl
          refine ⟨_, ⟨16, 3⟩, k5, h2, h3, h4, h5, hB ▸ hLen, fun _ hE => ?_⟩
          injection hE with hE
          subst hE
          rw [hB, decode_range_eq]
          rw [hLen, initBytes_append (initBytes_map none _)
            (initBytes_drop (n := 8) hR)]
          have hT : (encodeUInt .little 8 lo'.toNat ++ raw.drop 8).take 8 =
              encodeUInt .little 8 lo'.toNat :=
            take_append_length (encodeUInt .little 8 lo'.toNat) _
          have hD : (encodeUInt .little 8 lo'.toNat ++ raw.drop 8).drop 8 =
              raw.drop 8 :=
            drop_append_length (encodeUInt .little 8 lo'.toNat) _
          dsimp only
          rw [hT, hD, decode_le8, hHi]
          rfl

end

end Anneal.EquivV2.Direct
