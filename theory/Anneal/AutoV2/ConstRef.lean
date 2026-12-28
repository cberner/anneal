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
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.Panic

public section

/-!
# References to constants (`Anneal.AutoV2.ConstRef`)

rustc moves a constant such as the `0` in `assert_ne!(0, x)` to read-only
memory. Evaluating a reference to it allocates that memory. Nothing ever writes
to it, so it can join the snapshot from which the frame started
(`FrameOk.grow`), and the reference is then like one that a caller passed.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A leaf that owns no memory. -/
@[expose] def isIntsLeaf (p : Nat × Leaf) : Bool :=
  match p.2 with
  | .ints _ _ => true
  | _ => false

/-- Whether `bytes`, aligned to `2 ^ al`, hold a valid `pt` at `off`. -/
@[expose] noncomputable def constFits (pt : MirTy) (bytes : List RodataByte)
    (al off : Nat) : Bool :=
  match pointeeLeaves pt with
  | some (lay, ls) =>
    isSupportedV2DataTy pt && ls.all isIntsLeaf &&
      Nat.ble lay.alignLog2 al && alignedTo off lay.alignLog2 &&
      Nat.ble (off + lay.size) bytes.length &&
      isSliceAllInit (((bytes.map rodataByteToAllocByte).drop off).take
        lay.size)
  | none => false

/-- Whether an rvalue of type `ty` is a reference to a constant that the checker
supports. -/
@[expose] noncomputable def isConstRef (ty : MirTy) : Rvalue → Bool
  | .use (.constant c) | .useRetag (.constant c) =>
    match c.lit, asRef ty with
    | .rodataRef bytes al off none, some (.shared, pt) =>
      MirTy.beq c.ty ty && !tyHasDynV2 ty &&
        Nat.blt bytes.length isizeMaxBytes && Nat.ble al 29 &&
        Nat.blt off (Nat.pow 2 64) && constFits pt bytes al off
    | _, _ => false
  | _ => false

/-- The most bytes of a constant that `constAV` looks at. -/
@[expose] def maxTableBytes : Nat := 1024

/-- Description of a reference of type `ty` to a constant. For a small array of
unsigned integers, it contains the least and the greatest of them. -/
@[expose] noncomputable def constAV (ty : MirTy) : Rvalue → AV
  | .use (.constant c) | .useRetag (.constant c) =>
    match c.lit, asRef ty with
    | .rodataRef bytes _ off none, some (_, pt) =>
      match asIntArray pt with
      | some (w, false, n) =>
        if Nat.ble bytes.length maxTableBytes then
          match scan w n ((bytes.map rodataByteToAllocByte).drop off)
              (Nat.pow 2 128) 0 with
          | some (lo, hi) => .table lo hi n
          | none => .any
        else .any
      | _ => .any
    | _, _ => .any
  | _ => .any

/-- Forget the bounds of a constant table, or the variant of an enum. -/
@[expose] def AV.noTable : AV → AV
  | .table _ _ _ | .tag _ _ => .any
  | a => a

/-- `AV.noTable` for slots. -/
@[expose] def AS.noTable : AS → AS
  | .val a => .val a.noTable
  | .cell a => .cell a.noTable
  | .either a => .either a.noTable
  | s => s

/-- `AV.noTable` for frames. A rule that has no case for these references may
apply to plain ones. -/
@[expose] noncomputable def noTables (st : List AS) : List AS :=
  st.map AS.noTable

/-- How a step may change the snapshot of the active frame. -/
@[expose] def Grown (W : WriteSet) (B B' : MemoryState) : Prop :=
  B' = B ∨ (MemExt W B B' ∧ MemWf B')

section
variable {W : WriteSet} {B B' : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A description stays true if the snapshot grows. -/
theorem AVOk.base (hExt : MemExt W B B') : ∀ {a : AV} {ty : MirTy} {v : Val},
    AVOk W B tys ls ty a v → AVOk W B' tys ls ty a v
  | .any, _, _, h => ValOk.ext hExt h
  | .apart, _, _, h => ⟨ValOk.ext hExt h.1, h.2⟩
  | .table _ _ _, _, _, h => ⟨ValOk.ext hExt h.1, h.2.ext hExt⟩
  | .tag _ _, _, _, h => ⟨ValOk.ext hExt h.1, h.2.ext hExt h.1⟩
  | .variant _, _, _, h => ⟨ValOk.ext hExt h.1, h.2⟩
  | .pair _ _, _, _, ⟨t1, t2, v1, v2, h1, h2, h3, h4⟩ =>
    ⟨t1, t2, v1, v2, h1, h2, h3.base hExt, h4.base hExt⟩
  | .range _ _, _, _, h => h
  | .bool _, _, _, h => h
  | .test _ _ _ _ _, _, _, h => h
  | .discr _, _, _, h => h
  | .discrAt _ _ _, _, _, ⟨ht, tk, r, i, h1, h2, h3, h4, h5⟩ =>
    ⟨ht, tk, r, i, h1, h2, ValOk.ext hExt h3, h4.ext hExt h3, h5⟩
  | .own _, _, _, h => h
  | .ownSlice _ _, _, _, h => h
  | .rel _, _, _, h => h

theorem SlotOk.base (hExt : MemExt W B B') {ty : MirTy} {s : AS}
    {sl : LocalSlot} (h : SlotOk W B tys ls m ty s sl) :
    SlotOk W B' tys ls m ty s sl := by
  have hCell : ∀ {a : AV}, SlotOk W B tys ls m ty (.cell a) sl →
      SlotOk W B' tys ls m ty (.cell a) sl := fun h =>
    match h with
    | ⟨hs, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, hv⟩ =>
      ⟨hs, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, hv.base hExt⟩
  cases s with
  | dead => exact h
  | raw => exact h
  | junk => exact h
  | part a b =>
    have hP : ∀ {t : MirTy} {l : Bool} {o : Option Val}, PartOk W B t l o →
        PartOk W B' t l o := fun h hl =>
      match h hl with
      | ⟨v, h1, h2⟩ => ⟨v, h1, ValOk.ext hExt h2⟩
    exact match h with
    | ⟨t1, t2, o1, o2, h1, h2, h3, h4⟩ =>
      ⟨t1, t2, o1, o2, h1, h2, hP h3, hP h4⟩
  | val a => exact match h with | ⟨v, h1, h2⟩ => ⟨v, h1, h2.base hExt⟩
  | cell a => exact hCell h
  | either a =>
    exact match h.split with
    | .inl ⟨v, h1, h2⟩ => ⟨h.1, .inl ⟨v, h1, h2.base hExt⟩⟩
    | .inr hc => ⟨h.1, .inr (hCell hc).2⟩

theorem AVOk.noTable {a : AV} {ty : MirTy} {v : Val}
    (h : AVOk W B tys ls ty a v) : AVOk W B tys ls ty a.noTable v := by
  cases a with
  | table lo hi n => exact h.1
  | tag d i => exact h.1
  | _ => exact h

theorem AV.noTable_simple {a : AV} (h : a.isSimple = true) :
    a.noTable.isSimple = true := by
  cases a with
  | table lo hi n => rfl
  | tag d i => rfl
  | _ => exact h

theorem SlotOk.noTable {ty : MirTy} {s : AS} {sl : LocalSlot}
    (h : SlotOk W B tys ls m ty s sl) :
    SlotOk W B tys ls m ty s.noTable sl := by
  have hCell : ∀ {a : AV}, SlotOk W B tys ls m ty (.cell a) sl →
      SlotOk W B tys ls m ty (.cell a.noTable) sl := fun h =>
    match h with
    | ⟨hs, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, hv⟩ =>
      ⟨AV.noTable_simple hs, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8,
        hv.noTable⟩
  cases s with
  | val a => exact match h with | ⟨v, h1, h2⟩ => ⟨v, h1, h2.noTable⟩
  | cell a => exact hCell h
  | either a =>
    exact match h.split with
    | .inl ⟨v, h1, h2⟩ => ⟨AV.noTable_simple h.1, .inl ⟨v, h1, h2.noTable⟩⟩
    | .inr hc => ⟨AV.noTable_simple h.1, .inr (hCell hc).2⟩
  | _ => exact h

theorem FrameOk.noTables (h : FrameOk W B tys st ls m) :
    FrameOk W B tys (noTables st) ls m := by
  refine ⟨h.ext, h.wf, h.wdom, fun k ty hty => ?_, h.len, h.fresh, h.apart⟩
  exact match h.slots k ty hty with
  | ⟨s, sl, hs, hl, hOk⟩ => by
    refine ⟨s.noTable, sl, ?_, hl, hOk.noTable⟩
    change Trusted.MirSemantics.getElem? (st.map AS.noTable) k = _
    rw [getElem?_map, hs]
    rfl

/-- The memory of a local exists. -/
theorem FrameOk.alive (h : FrameOk W B tys st ls m) {k : LocalId}
    {aid : AllocId} {o : Nat} (hl : Trusted.MirSemantics.getElem? ls k =
      some (.indirect ⟨aid, o⟩)) : ∃ a, look m aid = some a := by
  have hk := lt_of_getElem? hl
  rw [h.len] at hk
  exact match getElem?_of_lt hk with
  | ⟨ty, hty⟩ => by
    exact match h.slots k ty hty with
    | ⟨s, sl, _, hl', hOk⟩ => by
      rw [hl] at hl'
      injection hl' with hl'
      subst hl'
      have hCell : ∀ {a : AV}, SlotOk W B tys ls m ty (.cell a)
          (.indirect ⟨aid, o⟩) → ∃ a, look m aid = some a := fun h =>
        match h with
        | ⟨_, _, al, _, _, h1, h2, _⟩ => by
          injection h1 with h1
          injection h1 with h1 _
          subst h1
          exact ⟨al, h2⟩
      cases s with
      | dead => injection (show LocalSlot.indirect _ = _ from hOk)
      | raw => exact match hOk with | ⟨_, h1⟩ => nomatch h1
      | part _ _ => exact match hOk with | ⟨_, _, _, _, _, h2, _⟩ => nomatch h2
      | junk => exact absurd rfl (hOk _)
      | val a => exact match hOk with | ⟨_, h1, _⟩ => nomatch h1
      | cell a => exact hCell hOk
      | either a =>
        exact match hOk.split with
        | .inl ⟨_, h1, _⟩ => nomatch h1
        | .inr hc => hCell hc

/-- The snapshot grows by the read-only memory of a constant. -/
theorem FrameOk.grow (h : FrameOk W B tys st ls m) (bytes : List AllocByte)
    (al : Nat) (hLen : bytes.length < isizeMaxBytes) :
    ∃ B', MemExt W B B' ∧ MemWf B' ∧
      look B' m.nextAllocId = some (freshRodata m bytes al) ∧
      FrameOk W B' tys st ls (allocRodataMemory m bytes al).1 := by
  have hu := allocRodataMemory_upd m bytes al
  have hNew : look m m.nextAllocId = none := by
    cases hl : look m m.nextAllocId with
    | none => rfl
    | some a => exact absurd (h.wf _ a hl).1 (Nat.lt_irrefl _)
  have hB : look B m.nextAllocId = none := by
    cases hb : look B m.nextAllocId with
    | none => rfl
    | some b =>
      exact match h.ext.keep _ b hb with
      | ⟨c, hc, _⟩ => by rw [hNew] at hc; injection hc
  have hv : MemUpd { B with nextAllocId := m.nextAllocId } m.nextAllocId
      (freshRodata m bytes al)
      (allocRodataMemory { B with nextAllocId := m.nextAllocId } bytes al).1 :=
    allocRodataMemory_upd { B with nextAllocId := m.nextAllocId } bytes al
  have hOld : ∀ {aid : AllocId} {a : Allocation}, look B aid = some a →
      aid ≠ m.nextAllocId ∧ look (allocRodataMemory
        { B with nextAllocId := m.nextAllocId } bytes al).1 aid = some a := by
    intro aid a ha
    have hne : aid ≠ m.nextAllocId := fun hc => by
      rw [hc, hB] at ha
      injection ha
    exact ⟨hne, (hv.other aid hne).trans ha⟩
  have hInv : ∀ {aid : AllocId} {a : Allocation}, look (allocRodataMemory
        { B with nextAllocId := m.nextAllocId } bytes al).1 aid = some a →
      (aid = m.nextAllocId ∧ a = freshRodata m bytes al) ∨
        (aid ≠ m.nextAllocId ∧ look B aid = some a) := by
    intro aid a ha
    cases hb : Nat.beq aid m.nextAllocId with
    | true =>
      have he := nat_eq_of_beq hb
      subst he
      rw [hv.same] at ha
      injection ha with ha
      exact .inl ⟨rfl, ha.symm⟩
    | false =>
      have hne : aid ≠ m.nextAllocId := fun hc => by
        rw [hc, nat_beq_refl] at hb
        injection hb
      exact .inr ⟨hne, (hv.other aid hne).symm.trans ha⟩
  have hExt : MemExt W B (allocRodataMemory
      { B with nextAllocId := m.nextAllocId } bytes al).1 :=
    ⟨fun aid a ha => ⟨a, (hOld ha).2, .refl _ a⟩, hv.size⟩
  refine ⟨_, hExt, fun aid a ha => ?_, hv.same, ?_⟩
  · exact match hInv ha with
    | .inl ⟨h1, h2⟩ => by
      subst h1
      subst h2
      exact ⟨hv.lt, hLen⟩
    | .inr ⟨_, hb⟩ => by
      exact match h.ext.keep aid a hb with
      | ⟨c, hc, hEv⟩ => by
        have hW := h.wf aid c hc
        rw [hEv.len] at hW
        exact ⟨Nat.lt_of_lt_of_le hW.1 hv.next, hW.2⟩
  · refine ⟨⟨fun aid a ha => ?_, Nat.succ_le_succ h.ext.size⟩,
      h.wf.upd hu hLen, fun aid i hw => ?_, fun k ty hty => ?_, h.len,
      fun k aid o hl => ?_, h.apart⟩
    · exact match hInv ha with
      | .inl ⟨h1, h2⟩ => by
        subst h1
        subst h2
        exact ⟨_, hu.same, .refl _ _⟩
      | .inr ⟨hne, hb⟩ => by
        exact match h.ext.keep aid a hb with
        | ⟨c, hc, hEv⟩ => ⟨c, (hu.other aid hne).trans hc, hEv⟩
    · exact match h.wdom aid i hw with
      | ⟨a, ha⟩ => ⟨a, (hOld ha).2⟩
    · exact match h.slots k ty hty with
      | ⟨s, sl, hs, hl, hOk⟩ => by
        exact ⟨s, sl, hs, hl, (hOk.base hExt).keep fun aid al _ hal =>
          (hu.other aid (fun he => by
            subst he
            rw [hNew] at hal
            injection hal)).trans hal⟩
    · cases hc : look (allocRodataMemory
          { B with nextAllocId := m.nextAllocId } bytes al).1 aid with
      | none => rfl
      | some a =>
        exact match hInv hc with
        | .inl ⟨h1, _⟩ => by
          subst h1
          exact match h.alive hl with
          | ⟨a', ha'⟩ => by rw [hNew] at ha'; injection ha'
        | .inr ⟨_, hb⟩ => by rw [h.fresh k aid o hl] at hb; injection hb

theorem bufWalk_ints (mu : Bool) (bs : List AllocByte)
    (vis : List AllocId) : ∀ {ls : List (Nat × Leaf)},
      ls.all isIntsLeaf = true → bufWalk m mu bs vis ls = .ok vis
  | [], _ => rfl
  | (_, .ints _ _) :: ls, h =>
    bufWalk_ints mu bs vis (ls := ls) (bool_and_right h)
  | (_, .vec _ _) :: _, h => nomatch bool_and_left h
  | (_, .other _ _ _) :: _, h => nomatch bool_and_left h

/-- The memory of a constant holds a valid value. -/
theorem const_points {pt : MirTy} {bytes : List RodataByte} {al off : Nat}
    (hf : constFits pt bytes al off = true) {aid : AllocId} {m' : MemoryState}
    (ha : look m' aid = some (freshRodata m (bytes.map rodataByteToAllocByte)
      al)) : PointsTo m' W false pt aid off := by
  unfold constFits at hf
  cases hp : pointeeLeaves pt with
  | none => rw [hp] at hf; injection hf
  | some q =>
    exact match q, hp with
    | (lay, lv), hp => by
      rw [hp] at hf
      dsimp only at hf
      have h1 := bool_and_left hf
      have h2 := bool_and_left h1
      have h3 := bool_and_left h2
      have hInts : lv.all isIntsLeaf = true := bool_and_right (bool_and_left h3)
      have hLen : (bytes.map rodataByteToAllocByte).length = bytes.length :=
        map_length _ bytes
      have hIn : off + lay.size ≤ (bytes.map rodataByteToAllocByte).length := by
        rw [hLen]
        exact (nat_ble_iff _ _).mp (bool_and_right h1)
      have hInit := (isSliceAllInit_window_iff _ hIn).mp (bool_and_right hf)
      refine ⟨_, lay, lv, [aid], hp, ha, rfl, (fun h => by cases h), ?_, hIn,
        fun q hq => ?_, bufWalk_ints false _ _ hInts, fun q hq => ?_⟩
      · change (Nat.ble lay.alignLog2 al && alignedTo off lay.alignLog2) = true
        rw [bool_and_right h3, bool_and_right h2]
        rfl
      · have hFit := (pointeeLeaves_inv hp).2.2.2.1 q hq
        have hI := all_mem hInts q hq
        exact match q, hFit, hI with
        | (_, .vec _ _), _, hI => nomatch hI
        | (_, .other _ _ _), _, hI => nomatch hI
        | (d, .ints n a), hFit, _ => by
          have hD : d + n ≤ lay.size :=
            (nat_ble_iff _ _).mp (bool_and_left (bool_and_left hFit))
          refine ⟨?_, fun i hi => ?_⟩
          · rw [length_drop]
            exact Nat.le_trans hD (le_sub_of_add_le hIn)
          · refine (hInit (d + i) (Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left hi d) hD)).congr ?_
            exact getElem?_drop _ off (d + i)
      · exact match q, all_mem hInts q hq with
        | (_, .vec _ _), hI => nomatch hI
        | (_, .other _ _ _), hI => nomatch hI
        | (_, .ints _ _), _ => fun hc => by injection hc

/-- What the semantics does for a reference to a constant. -/
theorem rodataRef_eq {pt : MirTy} (hShape : isPointeeShape pt = true)
    {bytes : List RodataByte} {al off : Nat}
    (hLt : Nat.blt bytes.length isizeMaxBytes = true)
    (hAl : Nat.ble al 29 = true) (hOff : Nat.blt off (Nat.pow 2 64) = true) :
    evalRodataRefConstV2 (.ref .shared pt) bytes al off none ls m =
      if !rodataPointeeOkV2 pt (bytes.map rodataByteToAllocByte) off then
        .error .unsupported
      else match refValidInMem
          (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1
          .shared pt
          (.ptr ⟨some m.nextAllocId, UInt64.ofNat off, .isize⟩) with
        | .error k => .error k
        | .ok () => .ok (.ref .shared pt,
          some (.ptr ⟨some m.nextAllocId, UInt64.ofNat off, .isize⟩), ls,
          (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1) := by
  unfold evalRodataRefConstV2
  rw [hLt, hAl, hOff]
  cases pt with
  | int w s => rfl
  | bool => rfl
  | char => rfl
  | array e n => rfl
  | vec e => rfl
  | struct_ l fs => rfl
  | _ => injection hShape

/-- The reference to a constant that is allocated in `m`. -/
@[expose] def constPtr (m : MemoryState) (off : Nat) : PtrVal :=
  ⟨some m.nextAllocId, UInt64.ofNat off, .isize⟩

/-- Evaluating a reference to a constant. The snapshot grows by its memory. -/
theorem constRef_eval (h : FrameOk W B tys st ls m) {pt : MirTy}
    {bytes : List RodataByte} {al off : Nat}
    (hLt : Nat.blt bytes.length isizeMaxBytes = true)
    (hAl : Nat.ble al 29 = true) (hOff : Nat.blt off (Nat.pow 2 64) = true)
    (hf : constFits pt bytes al off = true) :
    ∃ m' B', evalOperandToSlotV2 tys ls m
        (.constant ⟨.ref .shared pt, .rodataRef bytes al off none⟩) =
          .ok (.ref .shared pt, some (.ptr (constPtr m off)), ls, m') ∧
      refValidInMem m' .shared pt (.ptr (constPtr m off)) = .ok () ∧
      (MemExt W B B' ∧ MemWf B') ∧
      look B' m.nextAllocId =
        some (freshRodata m (bytes.map rodataByteToAllocByte) al) ∧
      FrameOk W B' tys st ls m' ∧
      RefOk B' W .shared pt (.ptr (constPtr m off)) := by
  have hLen : (bytes.map rodataByteToAllocByte).length < isizeMaxBytes := by
    rw [map_length]
    exact (nat_blt_iff _ _).mp hLt
  have hTo : (UInt64.ofNat off).toNat = off :=
    toNat_uint64_ofNat_lt ((nat_blt_iff _ _).mp hOff)
  have hu := allocRodataMemory_upd m (bytes.map rodataByteToAllocByte) al
  exact match h.grow (bytes.map rodataByteToAllocByte) al hLen with
  | ⟨B', h1, h2, h3, h4⟩ => by
    have hV : refValidInMem
        (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1 .shared pt
        (.ptr ⟨some m.nextAllocId, UInt64.ofNat off, .isize⟩) = .ok () := by
      refine PointsTo.refValid (W := W) .isize ?_
      rw [hTo]
      exact const_points hf hu.same
    refine ⟨_, B', ?_, hV, ⟨h1, h2⟩, h3, h4, rfl, _, rfl, ?_⟩
    · have hSup : isSupportedV2DataTy pt = true ∧
          isPointeeShape pt = true := by
        unfold constFits at hf
        cases hp : pointeeLeaves pt with
        | none => rw [hp] at hf; injection hf
        | some q =>
          exact match q, hp with
          | (lay, lv), hp => by
            rw [hp] at hf
            exact ⟨bool_and_left (bool_and_left (bool_and_left (bool_and_left
              (bool_and_left hf)))), pointeeLeaves_shape hp⟩
      have hOk : rodataPointeeOkV2 pt (bytes.map rodataByteToAllocByte) off =
          true := by
        unfold rodataPointeeOkV2
        rw [hSup.1]
        rfl
      change evalRodataRefConstV2 (.ref .shared pt) bytes al off none ls m = _
      rw [rodataRef_eq hSup.2 hLt hAl hOff, hOk, hV]
      rfl
    · change PointsTo B' W false pt m.nextAllocId (UInt64.ofNat off).toNat
      rw [hTo]
      exact const_points hf h3

/-- `constAV` describes a reference to a constant. -/
theorem constAV_ok (h : FrameOk W B tys st ls m) {B' : MemoryState}
    {pt cty : MirTy} {bytes : List RodataByte} {al off : Nat} {retag : Bool}
    (hOff : Nat.blt off (Nat.pow 2 64) = true)
    (hLook : look B' m.nextAllocId =
      some (freshRodata m (bytes.map rodataByteToAllocByte) al))
    (hR : ValOk B' W (.ref .shared pt) (.ptr (constPtr m off))) :
    AVOk W B' tys ls (.ref .shared pt) (constAV (.ref .shared pt)
      (if retag then
        .useRetag (.constant ⟨cty, .rodataRef bytes al off none⟩)
      else .use (.constant ⟨cty, .rodataRef bytes al off none⟩)))
      (.ptr (constPtr m off)) := by
  have hEq : constAV (.ref .shared pt) (if retag then
        .useRetag (.constant ⟨cty, .rodataRef bytes al off none⟩)
      else .use (.constant ⟨cty, .rodataRef bytes al off none⟩)) =
      match asIntArray pt with
      | some (w, false, n) =>
        if Nat.ble bytes.length maxTableBytes then
          match scan w n ((bytes.map rodataByteToAllocByte).drop off)
              (Nat.pow 2 128) 0 with
          | some (lo, hi) => .table lo hi n
          | none => .any
        else .any
      | _ => .any := by cases retag <;> rfl
  rw [hEq]
  cases hA : asIntArray pt with
  | none => exact hR
  | some q =>
    exact match q, hA with
    | (_, true, _), _ => hR
    | (w, false, n), hA => by
      have hTy := asIntArray_eq hA
      subst hTy
      dsimp only
      cases Nat.ble bytes.length maxTableBytes with
      | false => exact hR
      | true =>
        change AVOk W B' tys ls _ (match scan w n
            ((bytes.map rodataByteToAllocByte).drop off) (Nat.pow 2 128) 0 with
          | some (lo, hi) => .table lo hi n
          | none => .any) _
        cases hS : scan w n ((bytes.map rodataByteToAllocByte).drop off)
            (Nat.pow 2 128) 0 with
        | none => exact hR
        | some r =>
          exact match r, hS with
          | (lo, hi), hS => by
            refine ⟨hR, .array ⟨m.nextAllocId, _, rfl, hLook, fun i hi =>
              ⟨fun j _ hW => ?_, ?_⟩⟩⟩
            · exact match h.wdom _ _ hW with
              | ⟨a, ha⟩ => by rw [h.next_fresh.1] at ha; injection ha
            · have hTo : (constPtr m off).offsetBytes.toNat = off :=
                toNat_uint64_ofNat_lt ((nat_blt_iff _ _).mp hOff)
              rw [hTo]
              exact (scan_ok hS).2.2 i hi

/-- `isConstRef` is sound. -/
theorem isConstRef_ok (h : FrameOk W B tys st ls m) (vt : List VTableDesc)
    {ty : MirTy} {rv : Rvalue} (hc : isConstRef ty rv = true) :
    ∃ B', Grown W B B' ∧
      RvalOk W B' tys vt ls m ty rv (constAV ty rv) st := by
  have hMain : ∀ {c : ConstOperand}, (match c.lit, asRef ty with
      | .rodataRef bytes al off none, some (.shared, pt) =>
        MirTy.beq c.ty ty && !tyHasDynV2 ty &&
          Nat.blt bytes.length isizeMaxBytes && Nat.ble al 29 &&
          Nat.blt off (Nat.pow 2 64) && constFits pt bytes al off
      | _, _ => false) = true →
      ∃ B', Grown W B B' ∧
        RvalOk W B' tys vt ls m ty (.use (.constant c))
          (constAV ty (.use (.constant c))) st ∧
        RvalOk W B' tys vt ls m ty (.useRetag (.constant c))
          (constAV ty (.useRetag (.constant c))) st := by
    intro c hc
    cases hT : asRef ty with
    | none =>
      rw [hT] at hc
      exact match c, hc with
      | ⟨_, .rodataRef _ _ _ none⟩, hc | ⟨_, .rodataRef _ _ _ (some _)⟩, hc
      | ⟨_, .scalar _⟩, hc | ⟨_, .zeroSized⟩, hc | ⟨_, .rodataBytes _⟩, hc
      | ⟨_, .fnPtr _⟩, hc => nomatch hc
    | some q =>
      rw [hT] at hc
      exact match q, hT, c, hc with
      | (.mut, _), _, ⟨_, .rodataRef _ _ _ none⟩, hc
      | (.mut, _), _, ⟨_, .rodataRef _ _ _ (some _)⟩, hc
      | (.mut, _), _, ⟨_, .scalar _⟩, hc | (.mut, _), _, ⟨_, .zeroSized⟩, hc
      | (.mut, _), _, ⟨_, .rodataBytes _⟩, hc
      | (.mut, _), _, ⟨_, .fnPtr _⟩, hc
      | (.shared, _), _, ⟨_, .rodataRef _ _ _ (some _)⟩, hc
      | (.shared, _), _, ⟨_, .scalar _⟩, hc
      | (.shared, _), _, ⟨_, .zeroSized⟩, hc
      | (.shared, _), _, ⟨_, .rodataBytes _⟩, hc
      | (.shared, _), _, ⟨_, .fnPtr _⟩, hc => nomatch hc
      | (.shared, pt), hT, ⟨cty, .rodataRef bytes al off none⟩, hc => by
        have hT' := asRef_eq hT
        subst hT'
        have h1 := bool_and_left hc
        have h2 := bool_and_left h1
        have h3 := bool_and_left h2
        have h4 := bool_and_left h3
        have hTy := mirTy_beq_sound _ _ (bool_and_left h4)
        have hTy' : cty = .ref .shared pt := hTy
        subst hTy'
        have hDyn := bool_not_true_eq_false (bool_and_right h4)
        exact match constRef_eval h (bool_and_right h3) (bool_and_right h2)
            (bool_and_right h1) (bool_and_right hc) with
        | ⟨m', B', hE, hV, hG, hL, hF, hR⟩ => by
          have hOff := bool_and_right h1
          refine ⟨B', .inr hG,
            ⟨_, ls, m', ?_, hF,
              constAV_ok (retag := false) h hOff hL (.ref hR)⟩,
            ⟨_, ls, m', ?_, hF,
              constAV_ok (retag := true) h hOff hL (.ref hR)⟩⟩
          · unfold evalRvalueV2
            dsimp only
            rw [hE]
            dsimp only
            rw [mirTy_beq_refl]
            rfl
          · unfold evalRvalueV2
            dsimp only
            rw [hE]
            dsimp only
            rw [mirTy_beq_refl, hDyn]
            change (if !(refsValidInMem m' (.ref .shared pt)
              (.ptr (constPtr m off))) then _ else _) = _
            rw [ref_refsValid hV]
            rfl
  cases rv with
  | use o =>
    cases o with
    | constant c =>
      exact match hMain hc with
      | ⟨B', h1, h2, _⟩ => ⟨B', h1, h2⟩
    | _ => injection hc
  | useRetag o =>
    cases o with
    | constant c =>
      exact match hMain hc with
      | ⟨B', h1, _, h2⟩ => ⟨B', h1, h2⟩
    | _ => injection hc
  | _ => injection hc

end

end Anneal.AutoV2
